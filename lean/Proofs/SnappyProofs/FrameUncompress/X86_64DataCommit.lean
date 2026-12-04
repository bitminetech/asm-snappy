import SnappyProofs.FrameUncompress.X86_64ChecksumBody
import SnappyProofs.FrameUncompress.X86_64Continue

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.GetUncompressedLength.X86_64 (readOtherWord)
open EthLib.Networking.Snappy (maskedCrc)

theorem CursorValues.keepAfterChecksum {start : Invocation} {s final : Cpu} {used count : Nat}
    {bytes : ByteArray} {wanted : BitVec 32}
    (cursor : CursorValues start s used count) (checked : Checksum.BodyResult start s final bytes wanted)
    (accepted : wanted = (maskedCrc bytes).toBitVec) (fits : count + bytes.size < 2 ^ 64) :
    CursorValues start final used (count + bytes.size) := by
  have keep reg condition notCount := checked.kept reg condition notCount
  refine ⟨(keep .rbx rfl (by decide)).trans cursor.data,
    (congrArg BitVec.toNat (keep .r12 rfl (by decide))).trans cursor.size,
    (congrArg BitVec.toNat (keep .r13 rfl (by decide))).trans cursor.target,
    (keep .r14 rfl (by decide)).trans cursor.output,
    (congrArg BitVec.toNat (keep .r15 rfl (by decide))).trans cursor.consumed, ?_,
    (keep .rsp rfl (by decide)).trans cursor.stack⟩
  rw [checked.count, ite_eq_left accepted, cursor.producedWord, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]

structure DataCommitReady (start : Invocation) (s : Cpu) (used width : Nat) (prior bytes : ByteArray)
    (checksum : BitVec 32) : Prop where
  checksumEntry : Checksum.Setup start s (start.place.output + 24#64 + BitVec.ofNat 64 prior.size) bytes
  stored : s.mem.readSize .d (start.place.frameStart + 40#64) = checksum.zeroExtend 64
  cursor : CursorValues start s used prior.size
  memory : LoopMemory start s.mem prior
  widthWord : s.mem.readSize .q (start.place.frameStart + 56#64) = BitVec.ofNat 64 width
  input : used + 4 + width ≤ start.place.bytes.size
  output : prior.size + bytes.size ≤ start.place.length
  capacity : 24 + start.place.length ≤ start.place.capacity

def commitEvents (p : Placement) (prior bytes : ByteArray) (sum : BitVec 32) : List (List Access) :=
  Checksum.bodyEvents p (p.output + 24#64 + BitVec.ofNat 64 prior.size) bytes sum ++
  if sum = (maskedCrc bytes).toBitVec then advanceChunkEvents p else refusalEvents p.code .checksum

set_option maxRecDepth 27000 in
set_option maxHeartbeats 17000000 in
theorem replayDataCommit {start : Invocation} (entry : Entry start) {s : Cpu}
    {used width : Nat} {prior bytes : ByteArray} {sum : BitVec 32}
    (ready : DataCommitReady start s used width prior bytes sum) :
    ∃ final, Path start.place.code (commitEvents start.place prior bytes sum) s final ∧
      (commitEvents start.place prior bytes sum).length ≤ 24 + 10 * bytes.size ∧
      (if sum = (maskedCrc bytes).toBitVec
        then LoopCursor start final (used + 4 + width) (prior ++ bytes)
        else FinishState start final ∧ FinishState.result start final (.error .checksum)) := by
  obtain ⟨checked, replay, ticks, result⟩ := Checksum.replayBody entry ready.checksumEntry ready.stored
  have original : LoopMemory start s.mem (prior ++ bytes) :=
    ready.memory.appendOutput ready.checksumEntry.payload
  have doneFits : 24 + (prior ++ bytes).size ≤ start.place.capacity := by
    rw [ByteArray.size_append]
    have := ready.output
    have := ready.capacity
    omega
  have written : LoopMemory.Stability start.place s.mem checked.mem (prior ++ bytes) := by
    rw [result.memory]
    have first := LoopMemory.Stability.localWrite entry (memory := s.mem) doneFits (offset := 0)
      (.inl (by decide)) (start.place.code + 422#64)
    simp only [BitVec.add_zero] at first
    exact first.trans (LoopMemory.Stability.localWrite entry doneFits (offset := 8) (.inl (by decide)) _)
  have memory := original.retain entry result.cells doneFits written
  have stack : checked.regs.rsp = start.place.frameStart + 8#64 :=
    (result.kept .rsp rfl (by decide)).trans ready.cursor.stack
  by_cases correct : sum = (maskedCrc bytes).toBitVec
  · have pc : checked.rip = start.place.code + 460#64 := by rw [result.pc, ite_eq_left correct]
    have finite : prior.size + bytes.size < 2 ^ 64 := by
      have bound := s.regs.r13.isLt
      rw [ready.cursor.target] at bound
      have := ready.output
      omega
    have counters := ready.cursor.keepAfterChecksum result correct finite
    have counters' : CursorValues start checked used (prior ++ bytes).size := by rwa [ByteArray.size_append]
    have word : checked.mem.readSize .q (start.place.frameStart + 56#64) = BitVec.ofNat 64 width := by
      rw [result.memory, readOtherWord _ (localWordsApart entry (l := 56) (r := 8) (by decide) (by decide) (by decide)),
        readOtherWord _ (localWordApartFromCall entry (l := 56) (by decide) (by decide)), ready.widthWord]
    have shrunk : (prior ++ bytes).size ≤ start.place.length := by
      rw [ByteArray.size_append]
      exact ready.output
    obtain ⟨final, donePath, next⟩ := nextLoop entry pc result.live counters' memory word ready.input shrunk ready.capacity
    refine ⟨final, ?_, ?_, ?_⟩
    · simpa [commitEvents, correct] using replay.append donePath
    · unfold commitEvents
      rw [ite_eq_left correct, List.length_append, ticks, ite_eq_left correct,
        show (advanceChunkEvents start.place).length = 3 from rfl]
      omega
    · rwa [ite_eq_left correct]
  · have pc : checked.rip = start.place.code + 533#64 := by rw [result.pc, ite_eq_right correct]
    obtain ⟨final, halt, finish, refused⟩ := finishRefusal entry .checksum pc result.live stack memory
    refine ⟨final, ?_, ?_, ?_⟩
    · simpa [commitEvents, correct] using replay.append halt
    · unfold commitEvents
      have parts : (refusalEvents start.place.code .checksum).length = 2 := rfl
      rw [ite_eq_right correct, List.length_append, ticks, ite_eq_right correct, parts]
      omega
    · rw [ite_eq_right correct]
      exact ⟨finish, refused⟩

end Snappy.FrameUncompress.X86_64
