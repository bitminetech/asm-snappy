import SnappyProofs.FrameUncompress.RISCV64ByteStore
import SnappyProofs.FrameUncompress.RISCV64JumpRows

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Region Event site)

theorem compressedAddRow {start : Invocation} (entry : Entry start) (before : Cursor start) {offset : Nat}
    (dest : Reg) (imm : BitVec 6) (row : AtRow offset 2 (.C_ADDI (imm, .Regidx dest)))
    (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 offset) :
    ∃ after : Cursor start, Retires start.place.code (site start.place.code offset 2) before.machine after.machine ∧
      after.cpu = (before.cpu.put dest (before.cpu.reg dest + (imm.signExtend 12).signExtend 64)).advance 2 ∧
      after.memory = before.memory := by
  let value := (imm.signExtend 12).signExtend 64
  have native : RegisterRetires before.machine 2 (.C_ADDI (imm, .Regidx dest))
      ((before.cpu.put dest (before.cpu.reg dest + value)).advance 2) := by
    apply retire_expanded_register_write before.machine before.cpu before.registers 2 _
      (.ITYPE (imm.signExtend 12, .Regidx dest, .Regidx dest, .ADDI))
    · rfl
    · exact run_ITYPE _ before.cpu (before.registers.next (before.cpu.advance 2).pc) dest dest (imm.signExtend 12) .ADDI
  exact registerRow entry before row pc native rfl

private theorem transferRows :
    AtRow 234 4 (.BTYPE (20, .Regidx 0, .Regidx 30, .BEQ)) ∧
    AtRow 238 4 (.LOAD (0, .Regidx 7, .Regidx 6, true, 1)) ∧
    AtRow 242 4 (.STORE (0, .Regidx 6, .Regidx 5, 1)) ∧
    AtRow 246 2 (.C_ADDI (1, .Regidx 7)) ∧
    AtRow 248 2 (.C_ADDI (1, .Regidx 5)) ∧
    AtRow 250 2 (.C_ADDI (-1, .Regidx 30)) ∧
    AtRow 252 2 (.C_J (-9)) := by
  repeat' apply And.intro
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩

def copyByteEvents (p : Placement) (source destination : Addr) : List Event :=
  [site p.code 234 4, site p.code 238 4 [⟨.read, source, 1⟩], site p.code 242 4 [⟨.write, destination, 1⟩],
    site p.code 246 2, site p.code 248 2, site p.code 250 2, site p.code 252 2]

theorem copyDone {start : Invocation} (entry : Entry start) (before : Cursor start)
    (pc : before.cpu.pc = start.place.code + 234#64) (empty : before.cpu.reg 30 = 0#64) :
    ∃ after : Cursor start, Retires start.place.code (site start.place.code 234 4) before.machine after.machine ∧
      after.cpu = {before.cpu with pc := start.place.code + 254#64} ∧ after.memory = before.memory := by
  obtain ⟨after, step, view, mem⟩ := branchRow entry before 30 0 20 .BEQ transferRows.1 pc
    (target := 254) (by decide +kernel) (by decide)
  refine ⟨after, step, ?_, mem⟩
  rw [view]
  have taken : branchTaken .BEQ (before.cpu.reg 30) (before.cpu.reg 0) = true := by
    change (before.cpu.reg 30 == before.cpu.reg 0) = true
    rw [empty, reg_zero]
    rfl
  simp only [taken, ite_true]

private theorem advanceReg (s : CPU) (width : Nat) (r : Reg) : (s.advance width).reg r = s.reg r := rfl

structure TransferredByte (start : Invocation) (before after : Cursor start) : Prop where
  pc : after.cpu.pc = start.place.code + 234#64
  source : after.cpu.reg 7 = before.cpu.reg 7 + 1#64
  destination : after.cpu.reg 5 = before.cpu.reg 5 + 1#64
  count : after.cpu.reg 30 = before.cpu.reg 30 - 1#64
  memory : after.memory = before.memory.write8 (before.cpu.reg 5) (before.memory.read8 (before.cpu.reg 7))
  kept : ∀ r : Reg, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 30 → after.cpu.reg r = before.cpu.reg r

set_option maxRecDepth 26000 in
set_option maxHeartbeats 11000000 in
theorem copyOneByte {start : Invocation} (entry : Entry start) (before : Cursor start)
    (pc : before.cpu.pc = start.place.code + 234#64) (nonempty : before.cpu.reg 30 ≠ 0#64)
    (source : Within (start.place.borrowed ++ start.place.mutable) (before.cpu.reg 7) 1)
    (destination : Within start.place.mutable (before.cpu.reg 5) 1) :
    ∃ final : Cursor start, Path start.place.code (copyByteEvents start.place (before.cpu.reg 7) (before.cpu.reg 5))
      before.machine final.machine ∧ TransferredByte start before final := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6⟩ := transferRows
  obtain ⟨a, p0, aCpu, aMem⟩ := branchRow entry before 30 0 20 .BEQ r0 pc
    (target := 254) (by decide +kernel) (by decide)
  have no : branchTaken .BEQ (before.cpu.reg 30) (before.cpu.reg 0) = false := by
    change (before.cpu.reg 30 == before.cpu.reg 0) = false
    rw [reg_zero]
    exact Bool.eq_false_iff.mpr (fun equal => nonempty (beq_iff_eq.mp equal))
  have aPC : a.cpu.pc = start.place.code + 238#64 := by
    rw [aCpu]
    change start.place.code + BitVec.ofNat 64 (if branchTaken .BEQ (before.cpu.reg 30) (before.cpu.reg 0) then 254 else 238) = _
    rw [no]
    rfl
  have aReg (r : Reg) : a.cpu.reg r = before.cpu.reg r := by rw [aCpu]; rfl
  have sourceAddress : a.cpu.reg 7 + (0#12).signExtend 64 = before.cpu.reg 7 := by
    change a.cpu.reg 7 + 0#64 = _
    rw [BitVec.add_zero, aReg]
  obtain ⟨b, p1, bCpu, bMem⟩ := byteRow entry a 7 6 0 r1 aPC _ sourceAddress source
  have bPC : b.cpu.pc = start.place.code + 242#64 :=
    advancedPC (offset := 238) (width := 4) aPC (congrArg CPU.pc bCpu)
  have bDest : b.cpu.reg 5 = before.cpu.reg 5 := by
    rw [bCpu, advanceReg, reg_put]
    simp only [BitVec.reduceEq, ↓reduceIte, aReg]
  have dst : b.cpu.reg 5 + (0#12).signExtend 64 = before.cpu.reg 5 := by
    change b.cpu.reg 5 + 0#64 = _
    rw [BitVec.add_zero, bDest]
  obtain ⟨c, p2, cCpu, cMem⟩ := byteStoreRow entry b 5 6 0 r2 bPC (by decide) _ dst destination
  have cPC : c.cpu.pc = start.place.code + 246#64 :=
    advancedPC (offset := 242) (width := 4) bPC (congrArg CPU.pc cCpu)
  obtain ⟨d, p3, dCpu, dMem⟩ := compressedAddRow entry c 7 1 r3 cPC
  have dPC : d.cpu.pc = start.place.code + 248#64 :=
    advancedPC (offset := 246) (width := 2) cPC (congrArg CPU.pc dCpu)
  obtain ⟨e, p4, eCpu, eMem⟩ := compressedAddRow entry d 5 1 r4 dPC
  have ePC : e.cpu.pc = start.place.code + 250#64 :=
    advancedPC (offset := 248) (width := 2) dPC (congrArg CPU.pc eCpu)
  obtain ⟨f, p5, fCpu, fMem⟩ := compressedAddRow entry e 30 (-1) r5 ePC
  have fPC : f.cpu.pc = start.place.code + 252#64 :=
    advancedPC (offset := 250) (width := 2) ePC (congrArg CPU.pc fCpu)
  obtain ⟨g, p6, gCpu, gMem⟩ := jumpRow entry f (-9) r6 fPC (target := 234) (by decide +kernel) (by decide)
  have gReg (r : Reg) : g.cpu.reg r = f.cpu.reg r := by rw [gCpu]; rfl
  have sameMemory : g.memory = c.memory := gMem.trans (fMem.trans (eMem.trans dMem))
  have byte : (b.cpu.reg 6).setWidth 8 = before.memory.read8 (before.cpu.reg 7) := by
    rw [bCpu, advanceReg, reg_put]
    simp only [BitVec.reduceEq, ↓reduceIte, BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64), BitVec.setWidth_eq, aMem]
  have path : Path start.place.code (copyByteEvents start.place (before.cpu.reg 7) (before.cpu.reg 5))
      before.machine g.machine :=
    Path.step p0 (Path.step p1 (Path.step p2 (Path.step p3 (Path.step p4 (Path.step p5 (Path.step p6 (Path.done _)))))))
  refine ⟨g, path, ⟨congrArg CPU.pc gCpu, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [gReg, fCpu, eCpu, dCpu, cCpu, bCpu]
    simp only [advanceReg, reg_put, BitVec.reduceEq, ↓reduceIte, aReg]
    rfl
  · rw [gReg, fCpu, eCpu, dCpu, cCpu, bCpu]
    simp only [advanceReg, reg_put, BitVec.reduceEq, ↓reduceIte, aReg]
    rfl
  · rw [gReg, fCpu, eCpu, dCpu, cCpu, bCpu]
    simp only [advanceReg, reg_put, BitVec.reduceEq, ↓reduceIte, aReg]
    rw [BitVec.sub_eq_add_neg]
    rfl
  · rw [sameMemory, cMem, bMem, aMem, byte]
  · intro r ne5 ne6 ne7 ne30
    by_cases zero : r = 0
    · rw [zero, reg_zero, reg_zero]
    · rw [gReg, fCpu, eCpu, dCpu, cCpu, bCpu]
      simp only [advanceReg, reg_put, ite_eq_right ne5, ite_eq_right ne6, ite_eq_right ne7, ite_eq_right ne30, ite_eq_right zero, aReg]

end Snappy.FrameUncompress.RISCV64
