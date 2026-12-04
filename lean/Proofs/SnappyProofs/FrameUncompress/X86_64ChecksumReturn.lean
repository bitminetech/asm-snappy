import SnappyProofs.FrameUncompress.X86_64AdvanceChunk
import SnappyProofs.FrameUncompress.X86_64Identifier

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.UncompressBlock.X86_64 (trunc_small)

private def resultLoad : Instr := ⟨.mov .d (.reg .rax) (.mem (direct .rsp)), 3⟩
private def resultCompare : Instr := ⟨.bin .cmp .d (.reg .rax) (.mem (direct .rsp 32)), 4⟩

set_option maxRecDepth 25000 in
private theorem checksumExitRows :
    CheckedRow 422 resultLoad ∧ CheckedRow 425 resultCompare ∧ CheckedRow 429 ⟨.jcc .ne 102, 2⟩ ∧
    CheckedRow 431 (addFromStack .rbp 24 5) ∧ CheckedRow 436 ⟨.jmp (.rel 22), 2⟩ := by decide +kernel

private def checksumCompared (s : Cpu) : Cpu :=
  (s.setFlags (Flags.sub .d (Value.trunc .d s.regs.rax) (s.mem.readSize .d (s.regs.rsp + 32#64)) s.flags)).setRip
    (s.rip + 4#64)

set_option linter.unusedSimpArgs false in
private theorem checksumComparison (s : Cpu) (live : s.ms = none) :
    step resultCompare s = checksumCompared s := by
  have unlocked : (direct .rsp 32#64).lock = false := rfl
  simp [resultCompare, checksumCompared, step, Cpu.stopped, live, unlocked, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.readMem, directAddress, Regs.get]

def checksumReturnEvents (p : Placement) (ok : Bool) : List (List Access) :=
  [fetchEvent p.code 422 3 ++ [⟨.read, p.frameStart + 8#64, 4⟩],
    fetchEvent p.code 425 4 ++ [⟨.read, p.frameStart + 40#64, 4⟩],
    fetchEvent p.code 429 2] ++
  if ok then [fetchEvent p.code 431 5 ++ [⟨.read, p.frameStart + 32#64, 8⟩], fetchEvent p.code 436 2] else []

structure ChecksumReturn (start : Invocation) (s final : Cpu) (count : Val) (expected actual : BitVec 32) : Prop where
  pc : final.rip = start.place.code + (if expected = actual then 460#64 else 533#64)
  live : final.ms = none
  memory : final.mem = s.mem
  advanced : final.regs.rbp = (if expected = actual then s.regs.rbp + count else s.regs.rbp)
  kept : ∀ r : GPR, r ≠ .rax → r ≠ .rbp → final.regs.get r = s.regs.get r

set_option maxRecDepth 27000 in
set_option maxHeartbeats 10000000 in
theorem replayChecksumReturn {start : Invocation} (entry : Entry start) {s : Cpu} {count : Val}
    {expected actual : BitVec 32} (pc : s.rip = start.place.code + 422#64) (live : s.ms = none)
    (memory : CellFrame start s.mem) (stack : s.regs.rsp = start.place.frameStart + 8#64)
    (result : s.mem.readSize .d (start.place.frameStart + 8#64) = actual.zeroExtend 64)
    (stored : s.mem.readSize .d (start.place.frameStart + 40#64) = expected.zeroExtend 64)
    (span : s.mem.readSize .q (start.place.frameStart + 32#64) = count) :
    ∃ final, Path start.place.code (checksumReturnEvents start.place (decide (expected = actual))) s final ∧
      ChecksumReturn start s final count expected actual := by
  obtain ⟨r0, r1, r2, r3, r4⟩ := checksumExitRows
  let a := move s 3 .d .rax (actual.zeroExtend 64)
  let b := checksumCompared a
  let c := b.setRip (start.place.code + BitVec.ofNat 64 (if Cc.ne.eval b.flags then 533 else 429 + 2))
  have aPC : a.rip = start.place.code + 425#64 := by
    change s.rip + 3#64 = _
    rw [pc, BitVec.add_assoc] <;> rfl
  have bPC : b.rip = start.place.code + 429#64 := by
    change a.rip + 4#64 = _
    rw [aPC, BitVec.add_assoc] <;> rfl
  have aStep : step resultLoad s = a := by
    have h := loadDirect s live .d .rax .rsp 0 3
    change step resultLoad s = move s 3 .d .rax (s.mem.readSize .d (s.regs.rsp + 0#64)) at h
    rwa [BitVec.add_zero, stack, result] at h
  have sizeAt : a.regs.rsp + 32#64 = start.place.frameStart + 40#64 := by
    change s.regs.rsp + 32#64 = _
    rw [stack, BitVec.add_assoc] <;> rfl
  have aAccess : instructionAccesses resultLoad resultLoad.len s =
      fetchEvent start.place.code 422 3 ++ [⟨.read, start.place.frameStart + 8#64, 4⟩] := by
    simp only [resultLoad, instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses, List.append_nil, directAddress, Regs.get]
    change ([⟨.fetch, s.rip, 3⟩, ⟨.read, s.regs.rsp + 0#64, 4⟩] : List Access) = _
    rw [pc, BitVec.add_zero, stack]
    rfl
  have bAccess : instructionAccesses resultCompare resultCompare.len a =
      fetchEvent start.place.code 425 4 ++ [⟨.read, start.place.frameStart + 40#64, 4⟩] := by
    simp only [resultCompare, instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses, directAddress, Regs.get]
    change ([⟨.fetch, a.rip, 4⟩, ⟨.read, a.regs.rsp + 32#64, 4⟩] : List Access) = _
    rw [aPC, sizeAt]
    rfl
  have p0 := singleRow (before := s) (after := a) entry r0 memory pc live live aStep
  have p1 := singleRow (before := a) (after := b) entry r1 memory aPC live live (checksumComparison a live)
  have p2 := conditionalRow entry r2 bPC live memory
    (show BitVec.ofNat 64 (429 + 2) + 102 = 533#64 by decide +kernel) (by decide : 533 < 567)
  change Path start.place.code [fetchEvent start.place.code 429 2] b c at p2
  rw [aAccess] at p0
  rw [bAccess] at p1
  have mismatch : Cc.ne.eval b.flags = decide (expected ≠ actual) := by
    have fit (word : BitVec 32) : (word.zeroExtend 64).toNat < 2 ^ 32 :=
      by rw [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]; exact word.isLt
    have noTrunc (word : BitVec 32) : Value.trunc .d (word.zeroExtend 64) = word.zeroExtend 64 :=
      trunc_small .d _ (fit word)
    have left : a.regs.rax = actual.zeroExtend 64 := noTrunc actual
    have right : a.mem.readSize .d (a.regs.rsp + 32#64) = expected.zeroExtend 64 := by
      rw [sizeAt]
      exact stored
    change Bool.not ((Flags.sub .d (Value.trunc .d a.regs.rax) (a.mem.readSize .d (a.regs.rsp + 32#64)) a.flags).zf) = _
    rw [left, right, noTrunc actual, sizedCompareZero _ _ _ _ (fit actual) (fit expected)]
    have eq : actual.zeroExtend 64 = expected.zeroExtend 64 ↔ expected = actual := by
      constructor
      · intro same
        apply BitVec.eq_of_toNat_eq
        have bits := congrArg BitVec.toNat same
        simp only [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)] at bits
        exact bits.symm
      · rintro rfl
        rfl
    exact Bool.eq_iff_iff.mpr (by simp [eq])
  have front := p0.append (p1.append p2)
  by_cases good : expected = actual
  · have cPC : c.rip = start.place.code + 431#64 := by
      change start.place.code + BitVec.ofNat 64 (if Cc.ne.eval b.flags then 533 else 429 + 2) = _
      rw [mismatch]
      simp [good]
    let d := addedFromStack c .rbp 24 5
    let final := d.setRip (start.place.code + 460#64)
    have dPC : d.rip = start.place.code + 436#64 := by
      change c.rip + 5#64 = _
      rw [cPC, BitVec.add_assoc] <;> rfl
    have out : c.regs.rsp + 24#64 = start.place.frameStart + 32#64 := by
      change s.regs.rsp + 24#64 = _
      rw [stack, BitVec.add_assoc] <;> rfl
    have p3 := singleRow (before := c) (after := d) entry r3 memory cPC live live (addFromStackStep c live .rbp 24 5)
    have p4 := jumpRow entry r4 dPC live memory (show BitVec.ofNat 64 (436 + 2) + 22 = 460#64 by decide +kernel)
      (by decide : 460 < 567)
    have observed : instructionAccesses (addFromStack .rbp 24 5) (addFromStack .rbp 24 5).len c =
        fetchEvent start.place.code 431 5 ++ [⟨.read, start.place.frameStart + 32#64, 8⟩] := by
      simp only [addFromStack, instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses, directAddress, Regs.get]
      change ([⟨.fetch, c.rip, 5⟩, ⟨.read, c.regs.rsp + 24#64, 8⟩] : List Access) = _
      rw [cPC, out]
      rfl
    rw [observed] at p3
    refine ⟨final, ?_, ⟨?_, live, rfl, ?_, ?_⟩⟩
    · simpa [checksumReturnEvents, good] using front.append (p3.append p4)
    · simp [good, final, Cpu.setRip]
    · change s.regs.rbp + s.mem.readSize .q (c.regs.rsp + 24#64) = _
      rw [out, span, ite_eq_left good]
    · intro r notRax notRbp
      cases r <;> first | contradiction | rfl
  · refine ⟨c, ?_, ⟨?_, live, rfl, ?_, ?_⟩⟩
    · simpa [checksumReturnEvents, good] using front
    · change start.place.code + BitVec.ofNat 64 (if Cc.ne.eval b.flags then 533 else 429 + 2) = _
      rw [mismatch]
      simp [good]
    · rw [ite_eq_right good]
      rfl
    · intro r notRax _
      cases r <;> first | contradiction | rfl

end Snappy.FrameUncompress.X86_64
