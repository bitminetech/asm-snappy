import SnappyProofs.FrameUncompress.ARM64ChecksumValue
import SnappyProofs.FrameUncompress.ARM64CalleeTrace
import SnappyProofs.FrameUncompress.ARM64NativeTrace

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open EthLib.Networking.Snappy
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

structure ChecksumGrants (base : Addr) (s : State) (bytes : ByteArray) : Prop where
  input : Snappy.Crc32c.ARM64.CallInput (checksumState base s) bytes
  isolation : ∀ a, Snappy.Crc32c.ARM64.outputByte (checksumState base s) a →
    ¬Snappy.Crc32c.ARM64.readByteOwned (checksumState base s) a
  stackAligned : s.spAligned = true
  digestReadable : s.mem.canRead (s.sp + 96#64) 4 = true
  expectedReadable : s.mem.canRead (s.sp + 128#64) 4 = true
  stackOutsideCode : StackCodeSeparate base s.sp

private theorem expectedChecksumStable (m : Memory) (sp digest : Addr) :
    (m.write64 (sp + 96#64) digest).read32 (sp + 128#64) = m.read32 (sp + 128#64) := by
  apply write64_read32_outside
  intro i small j within equal
  rw [BitVec.add_assoc, BitVec.add_assoc] at equal
  have offsets := (BitVec.add_right_inj sp).mp equal
  have toNat := congrArg (fun p : Addr => p.toNat) offsets
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at toNat
  change (128 + i) % (2 ^ 64) = (96 + j) % (2 ^ 64) at toNat
  rw [Nat.mod_eq_of_lt (by omega : 128 + i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 96 + j < 2 ^ 64)] at toNat
  omega

structure ChunkChecksum (base : Addr) (before after : State) (decoded : ByteArray) : Prop where
  branch : after.pc = base + if
    before.mem.read32 (before.sp + 128#64) = (maskedCrc decoded).toBitVec then 396#64 else 528#64
  memory : after.mem = before.mem.write64 (before.sp + 96#64) ((maskedCrc decoded).toBitVec.setWidth 64)
  stack : after.sp = before.sp
  running : after.status = .Running
  code : Loaded base after.mem
  registers : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 28 → after.regs.regs i = before.regs.regs i
  stable : Snappy.UncompressBlock.ARM64.stableState after = Snappy.UncompressBlock.ARM64.stableState before

structure ChecksumReplay (origin : Invocation) (before after : State) (bytes : ByteArray)
    (trace : List Access) : Prop where
  existsCall : ∃ leafFinish events,
    WrapperSteps origin.code (checksumEntryRows before) before (checksumState origin.code before) ∧
    Snappy.Crc32c.ARM64.CallResult (checksumState origin.code before) leafFinish bytes events ∧
    (∀ e ∈ events, Snappy.Crc32c.ARM64.EventWithin (checksumState origin.code before) e) ∧
    WrapperSteps origin.code (checksumTestRows leafFinish) leafFinish after ∧
    trace = NativeTrace (checksumEntryRows before) ++
      (events.flatMap crcAccess ++ NativeTrace (checksumTestRows leafFinish))

theorem verifyChunkChecksum (verified : CalleeProofs) {origin : Invocation} {s : State} {bytes : ByteArray}
    (entry : Entry origin) (image : Loaded origin.code s.mem) (running : s.status = .Running)
    (pc : s.pc = origin.code + 368#64) (grants : ChecksumGrants origin.code s bytes) :
    ∃ exit count trace, ActualPath origin count trace s exit ∧ count ≤ 8 * bytes.size + 21 ∧
      ChunkChecksum origin.code s exit bytes ∧ ChecksumReplay origin s exit bytes trace := by
  let live := checksumState origin.code s
  have setup := enterChecksum image running pc
  obtain ⟨_, out, link, sp, sameMemory⟩ := checksumArguments origin.code s
  obtain ⟨finish, count, events, _, completed, bound, _, digest, footprint, abi, _⟩ :=
    Checksum.invoke (base := origin.code) verified grants.input grants.isolation
  have toChecksum := wrapperNativePath entry setup
  have throughCRC := Checksum.checksumPath entry (initial := live) rfl completed.2 abi.2.2 footprint.owned
  have bound : count ≤ 8 * bytes.size + 14 := by rwa [← grants.input.extent] at bound
  have returnPC : finish.pc = origin.code + 380#64 := abi.2.1.trans link
  have sameSP : finish.sp = s.sp :=
    (congrArg State.sp abi.1).trans sp
  have newMemory : finish.mem = s.mem.write64 (s.sp + 96#64) ((maskedCrc bytes).toBitVec.setWidth 64) := by
    rw [digest, sameMemory]
    change s.mem.write64 (live.readReg64 .x1) _ = _
    rw [out]
  have finalCode : Loaded origin.code finish.mem := by
    rw [newMemory]
    exact loadedAfterStackWrite image grants.stackOutsideCode 96 (by decide) _
  have stillAligned : finish.spAligned = true := by
    unfold State.spAligned
    rw [sameSP]
    exact grants.stackAligned
  have checkRead : finish.mem.canRead (finish.sp + 96#64) 4 = true := by
    rw [newMemory, sameSP]
    exact write64_keeps_readable _ _ _ _ _ grants.digestReadable
  have providedRead : finish.mem.canRead (finish.sp + 128#64) 4 = true := by
    rw [newMemory, sameSP]
    exact write64_keeps_readable _ _ _ _ _ grants.expectedReadable
  have comparePath := checkStoredChecksum finalCode abi.2.2 returnPC stillAligned checkRead providedRead
  let exit := checkedChecksum origin.code finish
  have left : finish.mem.read32 (finish.sp + 96#64) = (maskedCrc bytes).toBitVec := by
    rw [sameSP, newMemory]
    exact reloadDigest _ _ _
  have supplied : finish.mem.read32 (finish.sp + 128#64) = s.mem.read32 (s.sp + 128#64) := by
    rw [sameSP, newMemory]
    exact expectedChecksumStable _ _ _
  have good : checksumMatches finish ↔ s.mem.read32 (s.sp + 128#64) = (maskedCrc bytes).toBitVec := by
    unfold checksumMatches
    rw [left, supplied, eq_comm]
  have branch : exit.pc = origin.code + if s.mem.read32 (s.sp + 128#64) = (maskedCrc bytes).toBitVec
      then 396#64 else 528#64 := by
    simp [exit, checkedChecksum, State.setPC, good]
  have keep (i : BitVec 5) (low : 19 ≤ i.toNat) (high : i.toNat ≤ 28) : exit.regs.regs i = s.regs.regs i := by
    have notScratch : ¬Snappy.Crc32c.ARM64.scratch i := by
      unfold Snappy.Crc32c.ARM64.scratch
      rintro (h | h | h | h | h | h) <;> subst i <;> contradiction
    have not31 : i ≠ 31#5 := by intro equal; subst i; contradiction
    have actual := congrArg (fun state : State => state.regs.regs i) abi.1
    have finishReg : finish.regs.regs i = live.regs.regs i := by
      simpa [Snappy.Crc32c.ARM64.callerView, RegFile.read, not31, notScratch] using actual
    have not0 : i ≠ 0#5 := by intro equal; subst i; contradiction
    have not1 : i ≠ 1#5 := by intro equal; subst i; contradiction
    have not9 : i ≠ 9#5 := by intro equal; subst i; contradiction
    have not10 : i ≠ 10#5 := by intro equal; subst i; contradiction
    have not30 : i ≠ 30#5 := by intro equal; subst i; contradiction
    simp [exit, checkedChecksum, readStack32, compareWord, State.setPC, State.setPState, State.advancePC,
      State.writeReg64, RegFile.write, not9, not10]
    rw [finishReg]
    simp [live, checksumState, checksumInputArg, checksumResultArg, State.setPC, State.advancePC,
      State.writeReg64, RegFile.write, not0, not1, not30]
  have stable : Snappy.UncompressBlock.ARM64.stableState exit = Snappy.UncompressBlock.ARM64.stableState s := by
    have same := congrArg Snappy.UncompressBlock.ARM64.stableState abi.1
    exact same
  obtain ⟨exactFinish, exactEvents, exactCall⟩ := Snappy.Crc32c.ARM64.call grants.input
  obtain ⟨sameFinish, sameEvents⟩ := Snappy.Crc32c.ARM64.Run.deterministic completed.2 exactCall.ran
  rw [← sameFinish, ← sameEvents] at exactCall
  refine ⟨exit, _, _, toChecksum.append (throughCRC.append (wrapperNativePath entry comparePath)), ?_,
    ⟨branch, newMemory, sameSP, abi.2.2, finalCode, keep, stable⟩,
    ⟨finish, events, setup, exactCall, footprint.owned, comparePath, rfl⟩⟩
  change 3 + (events.length + 4) ≤ 8 * bytes.size + 21
  rw [← completed.1]
  omega

end Snappy.FrameUncompress.ARM64
