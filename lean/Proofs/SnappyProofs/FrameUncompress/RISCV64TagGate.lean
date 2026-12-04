import SnappyProofs.FrameUncompress.RISCV64HeaderRows

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event site)

theorem addImmediateRow {start : Invocation} (entry : Entry start) (before : Cursor start) {offset : Nat}
    (destination input : Reg) (imm : BitVec 12)
    (row : AtRow offset 4 (.ITYPE (imm, .Regidx input, .Regidx destination, .ADDI)))
    (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 offset) :
    ∃ after : Cursor start, Retires start.place.code (site start.place.code offset 4) before.machine after.machine ∧
      after.cpu = (before.cpu.put destination (before.cpu.reg input + imm.signExtend 64)).advance 4 ∧
      after.memory = before.memory := by
  have native : RegisterRetires before.machine 4 (.ITYPE (imm, .Regidx input, .Regidx destination, .ADDI))
      ((before.cpu.put destination (before.cpu.reg input + imm.signExtend 64)).advance 4) := by
    apply retire_register_write _ _ before.registers
    exact run_ITYPE _ before.cpu (before.registers.next (before.cpu.advance 4).pc) destination input imm .ADDI
  exact registerRow entry before row pc native rfl

private theorem firstTypeRows :
    AtRow 108 4 (.BTYPE (12, .Regidx 0, .Regidx 22, .BNE)) ∧
    AtRow 112 4 (.ITYPE (255, .Regidx 0, .Regidx 5, .ADDI)) ∧
    AtRow 116 4 (.BTYPE (338, .Regidx 5, .Regidx 28, .BNE)) := by
  repeat' apply And.intro
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩

def firstTagEvents (p : Placement) (used : Nat) : List Event :=
  [site p.code 108 4] ++ if used = 0 then [site p.code 112 4, site p.code 116 4] else []

private theorem advanceReg (s : CPU) (length : Nat) (r : Reg) : (s.advance length).reg r = s.reg r := rfl

set_option maxRecDepth 20000 in
theorem firstTagReplay {start : Invocation} (entry : Entry start) (before : Cursor start) {used : Nat} {tag : UInt8}
    (pc : before.cpu.pc = start.place.code + 108#64)
    (index : (before.cpu.reg 22).toNat = used) (type : before.cpu.reg 28 = laneWord tag) :
    ∃ final : Cursor start, Path start.place.code (firstTagEvents start.place used) before.machine final.machine ∧
      final.cpu.pc = start.place.code + (if used = 0 ∧ tag.toNat ≠ 255 then 454#64 else 120#64) ∧
      final.memory = before.memory ∧ ∀ r : Reg, r ≠ 5 → final.cpu.reg r = before.cpu.reg r := by
  obtain ⟨r0, r1, r2⟩ := firstTypeRows
  obtain ⟨a, p0, aCpu, aMem⟩ := branchRow entry before 22 0 12 .BNE r0 pc
    (target := 120) (by decide +kernel) (by decide)
  have aReg (r : Reg) : a.cpu.reg r = before.cpu.reg r := by rw [aCpu]; rfl
  have nonzero : branchTaken .BNE (before.cpu.reg 22) (before.cpu.reg 0) = decide (used ≠ 0) := by
    change (before.cpu.reg 22 != before.cpu.reg 0) = _
    rw [reg_zero]
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, decide_eq_true_eq]
    constructor
    · intro nonzero eq
      apply nonzero
      apply BitVec.eq_of_toNat_eq
      exact index.trans eq
    · intro nonzero eq
      apply nonzero
      exact index.symm.trans (congrArg BitVec.toNat eq)
  by_cases first : used = 0
  · have aPC : a.cpu.pc = start.place.code + 112#64 := by
      rw [aCpu]
      change start.place.code + BitVec.ofNat 64 (if branchTaken .BNE (before.cpu.reg 22) (before.cpu.reg 0) then 120 else 112) = _
      rw [nonzero]
      simp [first]
    obtain ⟨b, p1, bCpu, bMem⟩ := addImmediateRow entry a 5 0 255 r1 aPC
    have bPC : b.cpu.pc = start.place.code + 116#64 :=
      advancedPC (offset := 112) (width := 4) aPC (congrArg CPU.pc bCpu)
    have mode : b.cpu.reg 5 = 255#64 := by
      rw [bCpu, advanceReg, reg_put]
      simp only [BitVec.reduceEq, ↓reduceIte, reg_zero]
      rfl
    have typeEq : b.cpu.reg 28 = laneWord tag := by
      rw [bCpu, advanceReg, reg_put]
      simp only [BitVec.reduceEq, ↓reduceIte, aReg, type]
    have identification : branchTaken .BNE (b.cpu.reg 28) (b.cpu.reg 5) = decide (tag.toNat ≠ 255) := by
      change (b.cpu.reg 28 != b.cpu.reg 5) = _
      rw [mode, typeEq]
      apply Bool.eq_iff_iff.mpr
      simp only [bne_iff_ne, decide_eq_true_eq]
      constructor
      · intro wrong correct
        apply wrong
        apply BitVec.eq_of_toNat_eq
        exact (laneWordNat tag).trans correct
      · intro wrong correct
        apply wrong
        exact (laneWordNat tag).symm.trans (congrArg BitVec.toNat correct)
    obtain ⟨c, p2, cCpu, cMem⟩ := branchRow entry b 28 5 338 .BNE r2 bPC
      (target := 454) (by decide +kernel) (by decide)
    refine ⟨c, ?_, ?_, cMem.trans (bMem.trans aMem), ?_⟩
    · simpa only [firstTagEvents, first, ite_true, List.cons_append, List.nil_append] using
        Path.step p0 (Path.step p1 (Path.step p2 (.done _)))
    · rw [cCpu]
      change start.place.code + BitVec.ofNat 64 (if branchTaken .BNE (b.cpu.reg 28) (b.cpu.reg 5) then 454 else 120) = _
      rw [identification]
      by_cases good : tag.toNat = 255 <;> simp [good, first]
    · intro r keep
      by_cases zero : r = 0
      · rw [zero, reg_zero, reg_zero]
      · have cReg : c.cpu.reg r = b.cpu.reg r := by rw [cCpu]; rfl
        rw [cReg, bCpu, advanceReg, reg_put, ite_eq_right zero, ite_eq_right keep, aReg]
  · refine ⟨a, ?_, ?_, aMem, fun r _ => aReg r⟩
    · simpa only [firstTagEvents, first, ite_false, List.append_nil] using Path.step p0 (.done _)
    · rw [aCpu]
      change start.place.code + BitVec.ofNat 64 (if branchTaken .BNE (before.cpu.reg 22) (before.cpu.reg 0) then 120 else 112) = _
      rw [nonzero]
      simp [first]

end Snappy.FrameUncompress.RISCV64
