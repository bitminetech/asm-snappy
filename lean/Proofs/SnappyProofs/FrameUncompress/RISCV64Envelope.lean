import SnappyProofs.FrameUncompress.RISCV64StartLoop
import SnappyProofs.FrameUncompress.RISCV64TagGate
import SnappyProofs.FrameUncompress.RISCV64RawIteration

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event site)

private theorem typeRows :
    AtRow 120 4 (.ITYPE (-2, .Regidx 28, .Regidx 5, .ADDI)) ∧
    AtRow 124 4 (.ITYPE (125, .Regidx 0, .Regidx 6, .ADDI)) ∧
    AtRow 128 4 (.BTYPE (330, .Regidx 5, .Regidx 6, .BGEU)) := by
  repeat' apply And.intro
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩

private theorem fitsRows :
    AtRow 132 4 (.RTYPE (.Regidx 22, .Regidx 18, .Regidx 5, .SUB)) ∧
    AtRow 136 2 (.C_ADDI (-4, .Regidx 5)) ∧
    AtRow 138 4 (.BTYPE (332, .Regidx 24, .Regidx 5, .BLTU)) ∧
    AtRow 142 2 (.C_ADDI (4, .Regidx 7)) := by
  repeat' apply And.intro
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩

def unsupportedTag (tag : UInt8) : Prop := 2 ≤ tag.toNat ∧ tag.toNat ≤ 127

instance (tag : UInt8) : Decidable (unsupportedTag tag) := by unfold unsupportedTag; infer_instance

def typeEvents (p : Placement) : List Event := [site p.code 120 4, site p.code 124 4, site p.code 128 4]

def envelopeEvents (p : Placement) (used count : Nat) : List Event :=
  [site p.code 132 4, site p.code 136 2, site p.code 138 4] ++
    if p.bytes.size < used + 4 + count then [] else [site p.code 142 2]

private theorem advanceReg (s : CPU) (width : Nat) (r : Reg) : (s.advance width).reg r = s.reg r := rfl

set_option maxHeartbeats 12000000 in
theorem reject_unskippable {start : Invocation} (entry : Entry start) (before : Cursor start)
    {tag : UInt8} (pc : before.cpu.pc = start.place.code + 120#64)
    (header : before.cpu.reg 28 = laneWord tag) :
    ∃ after : Cursor start, Path start.place.code (typeEvents start.place) before.machine after.machine ∧
      after.cpu.pc = start.place.code + (if unsupportedTag tag then 458#64 else 132#64) ∧
      after.memory = before.memory ∧ ∀ r : Reg, r ≠ 5 → r ≠ 6 → after.cpu.reg r = before.cpu.reg r := by
  obtain ⟨r0, r1, r2⟩ := typeRows
  obtain ⟨a, p0, aView, aMem⟩ := addImmediateRow entry before 5 28 (-2) r0 pc
  have apc : a.cpu.pc = start.place.code + 124#64 := advancedPC pc (congrArg CPU.pc aView)
  obtain ⟨b, p1, bView, bMem⟩ := addImmediateRow entry a 6 0 125 r1 apc
  have bpc : b.cpu.pc = start.place.code + 128#64 := advancedPC apc (congrArg CPU.pc bView)
  have code : b.cpu.reg 5 = laneWord tag - 2#64 := by
    rw [bView, advanceReg, reg_put, aView, advanceReg, reg_put]
    simp only [BitVec.reduceEq, ↓reduceIte, header]
    rw [BitVec.sub_eq_add_neg]
    rfl
  have limit : b.cpu.reg 6 = 125#64 := by
    rw [bView, advanceReg, reg_put]
    simp only [BitVec.reduceEq, ↓reduceIte, reg_zero]
    rfl
  have choice : branchTaken .BGEU (b.cpu.reg 6) (b.cpu.reg 5) = decide (unsupportedTag tag) := by
    rw [branchTaken, code, limit]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, unsupportedTag]
    change (laneWord tag - 2#64).toNat ≤ 125 ↔ _
    rw [BitVec.toNat_sub, laneWordNat]
    have range : tag.toNat < 256 := tag.toBitVec.isLt
    change (2 ^ 64 - 2 + tag.toNat) % 2 ^ 64 ≤ 125 ↔ _
    omega
  obtain ⟨c, p2, cView, cMem⟩ := branchRow entry b 6 5 330 .BGEU r2 bpc
    (target := 458) (by decide +kernel) (by decide)
  refine ⟨c, Path.step p0 (Path.step p1 (Path.step p2 (.done _))), ?_, cMem.trans (bMem.trans aMem), ?_⟩
  · have destination := congrArg CPU.pc cView
    change c.cpu.pc = start.place.code + BitVec.ofNat 64 (if branchTaken .BGEU (b.cpu.reg 6) (b.cpu.reg 5)
      then 458 else 132) at destination
    rw [destination, choice]
    by_cases bad : unsupportedTag tag <;> simp [bad]
  · intro r x y
    by_cases zero : r = 0
    · rw [zero, reg_zero, reg_zero]
    · have unchanged : c.cpu.reg r = b.cpu.reg r := by rw [cView]; rfl
      rw [unchanged, bView, aView]
      simp only [advanceReg, reg_put, ite_eq_right zero, ite_eq_right x, ite_eq_right y]

set_option maxHeartbeats 15000000 in
theorem check_envelope {start : Invocation} (entry : Entry start) (before : Cursor start) {used size : Nat}
    (pc : before.cpu.pc = start.place.code + 132#64)
    (input : (before.cpu.reg 18).toNat = start.place.bytes.size)
    (offset : (before.cpu.reg 22).toNat = used)
    (count : (before.cpu.reg 24).toNat = size)
    (headerFits : used + 4 ≤ start.place.bytes.size) :
    ∃ after : Cursor start, Path start.place.code (envelopeEvents start.place used size) before.machine after.machine ∧
      after.cpu.pc = start.place.code + (if start.place.bytes.size < used + 4 + size then 470#64 else 144#64) ∧
      after.memory = before.memory ∧ (∀ r : Reg, r ≠ 5 → r ≠ 7 → after.cpu.reg r = before.cpu.reg r) ∧
      (used + 4 + size ≤ start.place.bytes.size → after.cpu.reg 7 = before.cpu.reg 7 + 4#64) := by
  obtain ⟨r0, r1, r2, r3⟩ := fitsRows
  obtain ⟨a, p0, aView, aMem⟩ := subRow entry before 5 18 22 r0 pc
  have apc : a.cpu.pc = start.place.code + 136#64 := advancedPC pc (congrArg CPU.pc aView)
  obtain ⟨b, p1, bView, bMem⟩ := compressedAddRow entry a 5 (-4) r1 apc
  have bpc : b.cpu.pc = start.place.code + 138#64 := advancedPC apc (congrArg CPU.pc bView)
  have sizeWord : b.cpu.reg 24 = before.cpu.reg 24 := by
    rw [bView, advanceReg, reg_put, aView, advanceReg, reg_put]
    rfl
  have remain : (b.cpu.reg 5).toNat = start.place.bytes.size - used - 4 := by
    have inside : before.cpu.reg 22 ≤ before.cpu.reg 18 := by
      change (before.cpu.reg 22).toNat ≤ (before.cpu.reg 18).toNat
      rw [offset, input]
      omega
    have sizeA : (a.cpu.reg 5).toNat = start.place.bytes.size - used := by
      rw [aView, advanceReg, reg_put]
      simp only [BitVec.reduceEq, ↓reduceIte]
      rw [BitVec.toNat_sub_of_le inside, input, offset]
    have fits : 4#64 ≤ a.cpu.reg 5 := by
      change 4 ≤ (a.cpu.reg 5).toNat
      rw [sizeA]
      omega
    rw [bView, advanceReg, reg_put]
    simp only [BitVec.reduceEq, ↓reduceIte]
    change (a.cpu.reg 5 + (-4#64)).toNat = _
    rw [← BitVec.sub_eq_add_neg, BitVec.toNat_sub_of_le fits, sizeA]
    rfl
  have choice : branchTaken .BLTU (b.cpu.reg 5) (b.cpu.reg 24) =
      decide (start.place.bytes.size < used + 4 + size) := by
    rw [branchTaken, remain, sizeWord, count]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)
  obtain ⟨c, p2, cView, cMem⟩ := branchRow entry b 5 24 332 .BLTU r2 bpc
    (target := 470) (by decide +kernel) (by decide)
  have cReg (r : Reg) (neq : r ≠ 5) : c.cpu.reg r = before.cpu.reg r := by
    by_cases zero : r = 0
    · rw [zero, reg_zero, reg_zero]
    · have unchanged : c.cpu.reg r = b.cpu.reg r := by rw [cView]; rfl
      rw [unchanged, bView, aView]
      simp only [advanceReg, reg_put, ite_eq_right zero, ite_eq_right neq]
  have cpc := congrArg CPU.pc cView
  change c.cpu.pc = start.place.code + BitVec.ofNat 64 (if branchTaken .BLTU (b.cpu.reg 5) (b.cpu.reg 24)
    then 470 else 142) at cpc
  rw [choice] at cpc
  by_cases short : start.place.bytes.size < used + 4 + size
  · refine ⟨c, ?_, ?_, cMem.trans (bMem.trans aMem), fun r a _ => cReg r a, ?_⟩
    · simpa [envelopeEvents, short] using Path.step p0 (Path.step p1 (Path.step p2 (.done _)))
    · simpa [short] using cpc
    · intro contradiction
      omega
  · have ready : c.cpu.pc = start.place.code + 142#64 := by simpa [short] using cpc
    obtain ⟨d, p3, dView, dMem⟩ := compressedAddRow entry c 7 4 r3 ready
    have done : d.cpu.pc = start.place.code + 144#64 := advancedPC ready (congrArg CPU.pc dView)
    refine ⟨d, ?_, ?_, dMem.trans (cMem.trans (bMem.trans aMem)), ?_, ?_⟩
    · simpa [envelopeEvents, short] using Path.step p0 (Path.step p1 (Path.step p2 (Path.step p3 (.done _))))
    · simpa [short] using done
    · intro r n5 n7
      by_cases zero : r = 0
      · rw [zero, reg_zero, reg_zero]
      · rw [dView, advanceReg, reg_put, ite_eq_right zero, ite_eq_right n7, cReg r n5]
    · intro _
      rw [dView, advanceReg, reg_put]
      simp only [BitVec.reduceEq, ↓reduceIte]
      rw [cReg 7 (by decide)]
      rfl

end Snappy.FrameUncompress.RISCV64
