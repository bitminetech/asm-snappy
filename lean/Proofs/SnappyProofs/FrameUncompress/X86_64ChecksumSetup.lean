import SnappyProofs.FrameUncompress.X86_64LocalRows
import SnappyProofs.FrameUncompress.X86_64ChecksumEntry

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access Region)
open Snappy.GetUncompressedLength.X86_64 (readOtherWord readSize_writeSize_q disjointSubregions)

namespace Checksum

open Snappy.Crc32c.X86_64 (startWord lengthWord Payload)

theorem payloadFromRead {memory : Mem} {base : Val} {bytes : List UInt8}
    (reads : ∀ i (within : i < bytes.length),
      memory.read (base + BitVec.ofNat 64 i) = (bytes[i]'within).toBitVec) :
    Payload memory base bytes := by
  induction bytes generalizing base with
  | nil => trivial
  | cons byte tail ih =>
    refine ⟨?_, ih ?_⟩
    · have first := reads 0 (by simp)
      change memory.read (base + 0#64) = byte.toBitVec at first
      rwa [BitVec.add_zero] at first
    · intro i within
      have next := reads (i + 1) (by simp only [List.length_cons]; omega)
      change memory.read (base + BitVec.ofNat 64 (i + 1)) = (tail[i]'within).toBitVec at next
      rwa [Nat.add_comm i 1, BitVec.ofNat_add, ← BitVec.add_assoc] at next

private def payloadArg : Instr := ⟨.lea .q .rdi (direct .rsp 16), 5⟩
private def outputArg : Instr := ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩
private def crcCall : Instr := ⟨.call (.rel (-2454#64)), 5⟩

set_option maxRecDepth 25000 in
private theorem rows :
    CheckedRow 409 payloadArg ∧ CheckedRow 414 outputArg ∧ CheckedRow 417 crcCall ∧
    CheckedRow 297 ⟨.jmp (.rel 110), 2⟩ := by decide +kernel

theorem rawJump {start : Invocation} (entry : Entry start) {s : Cpu}
    (pc : s.rip = start.place.code + 297#64) (live : s.ms = none) (cells : CellFrame start s.mem) :
    Path start.place.code [fetchEvent start.place.code 297 2] s (s.setRip (start.place.code + 409#64)) :=
  jumpRow entry rows.2.2.2 pc live cells (by decide +kernel) (by decide)

def setupEvents (p : Placement) : List (List Access) :=
  [fetchEvent p.code 409 5, fetchEvent p.code 414 3, callEvent p 417]

structure Setup (start : Invocation) (s : Cpu) (base : Val) (bytes : ByteArray) : Prop where
  pc : s.rip = start.place.code + 409#64
  live : s.ms = none
  memory : CellFrame start s.mem
  stack : s.regs.rsp = start.place.frameStart + 8#64
  address : s.mem.readSize .q (start.place.frameStart + 24#64) = base
  size : (s.mem.readSize .q (start.place.frameStart + 32#64)).toNat = bytes.size
  output : start.place.outputBytes.contains base bytes.size
  payload : ∀ i (within : i < bytes.size), s.mem.read (base + BitVec.ofNat 64 i) = (bytes[i]'within).toBitVec

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12500000 in
theorem replaySetup {start : Invocation} (entry : Entry start) {s : Cpu} {base : Val} {bytes : ByteArray}
    (ready : Setup start s base bytes) :
    ∃ final, Path start.place.code (setupEvents start.place) s final ∧ Ready start final bytes ∧
      final.mem = s.mem.writeSize .q start.place.frameStart (start.place.code + 422#64) ∧
      startWord final = base ∧
      (∀ r : GPR, r ≠ .rdi → r ≠ .rsi → r ≠ .rsp → final.regs.get r = s.regs.get r) := by
  let a := move s 5 .q .rdi (start.place.frameStart + 24#64)
  let b := move a 3 .q .rsi (start.place.frameStart + 8#64)
  let final := (b.push .q (start.place.code + 422#64)).setRip (crcBase start.place.code)
  have aPC : a.rip = start.place.code + 414#64 := by
    change s.rip + 5#64 = _
    rw [ready.pc, BitVec.add_assoc] <;> rfl
  have bPC : b.rip = start.place.code + 417#64 := by
    change a.rip + 3#64 = _
    rw [aPC, BitVec.add_assoc] <;> rfl
  have aStep : step payloadArg s = a := by
    have address : s.regs.rsp + 16#64 = start.place.frameStart + 24#64 := by
      rw [ready.stack, BitVec.add_assoc] <;> rfl
    have native : step payloadArg s = move s 5 .q .rdi (s.regs.rsp + 16#64) := by
      simp [payloadArg, step, Cpu.stopped, ready.live, move, direct, Ea.offset, Regs.get]
    rwa [address] at native
  have bStep : step outputArg a = b := by
    have native := moveWord a ready.live .rsi .rsp 3
    change step outputArg a = move a 3 .q .rsi s.regs.rsp at native
    rwa [ready.stack] at native
  have p0 := fetchOnlyRow (before := s) (after := a) entry rows.1 ready.memory ready.pc ready.live ready.live aStep rfl
  have p1 := fetchOnlyRow (before := a) (after := b) entry rows.2.1 ready.memory aPC ready.live ready.live bStep rfl
  have target : start.place.code + BitVec.ofNat 64 (417 + 5) + (-2454#64) = start.place.crcCode.base := by
    change start.place.code + 422#64 + (-2454#64) = start.place.code - 2032#64
    bv_omega
  have call := callRow (callee := start.place.crcCode) entry rows.2.2.1 bPC ready.live ready.memory ready.stack
    (by simp [Placement.codeRegions]) (by change 0 < 68; decide) target
  obtain ⟨p2, mem, cells, stack⟩ := call
  change Path start.place.code [callEvent start.place 417] b final at p2
  change final.mem = s.mem.writeSize .q start.place.frameStart (start.place.code + 422#64) at mem
  have source : startWord final = base := by
    change final.mem.readSize .q (start.place.frameStart + 24#64) = _
    rw [mem, readOtherWord _ (localWordApartFromCall entry (l := 24)
      (by decide) (by decide)), ready.address]
  have size : (lengthWord final).toNat = bytes.size := by
    change (final.mem.readSize .q (start.place.frameStart + 24#64 + 8#64)).toNat = _
    rw [BitVec.add_assoc]
    change (final.mem.readSize .q (start.place.frameStart + 32#64)).toNat = _
    rw [mem, readOtherWord _ (localWordApartFromCall entry (l := 32)
      (by decide) (by decide)), ready.size]
  have output := entry.mutableValid (region := start.place.outputBytes) (by simp [Placement.mutable])
  have scratch := entry.mutableValid (region := start.place.scratch) (by simp [Placement.mutable])
  have disjoint := (List.pairwise_cons.mp entry.disjointOwned).1 start.place.outputBytes (by simp)
  have link := localOwned entry (offset := 0) (width := 8) (by decide) (by decide)
  have linkOwn : start.place.scratch.contains start.place.frameStart 8 := by
    simpa only [localSlot, BitVec.add_zero] using link
  have mapped := entry.mapped start.place.outputBytes (List.mem_append_right _ (by simp [Placement.mutable]))
  refine ⟨final, p0.append (p1.append p2), ⟨rfl, ready.live, cells, stack, rfl, rfl, ?_, size.symm, ?_, ?_⟩, mem, source, ?_⟩
  · rw [mem, readSize_writeSize_q]
  · rw [source]
    exact Nat.lt_of_le_of_lt (Nat.le_trans ready.output.2 mapped) (by decide)
  · rw [source]
    apply payloadFromRead
    intro i inside
    have within : i < bytes.size := by
      rwa [Array.length_toList] at inside
    have location := laneInRegion output ready.output within
    have separate : ¬start.place.scratch.contains (base + BitVec.ofNat 64 i) 1 := by
      intro overlap
      exact Snappy.ReadLength.X86_64.distinctAddresses disjoint overlap location
    rw [mem, storeOutside _ scratch linkOwn _ separate, ready.payload i within]
    rfl
  · intro r notInput notOutput notStack
    cases r <;> first | contradiction | rfl

end Checksum

end Snappy.FrameUncompress.X86_64
