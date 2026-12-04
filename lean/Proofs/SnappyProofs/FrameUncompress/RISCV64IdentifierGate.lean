import SnappyProofs.FrameUncompress.RISCV64TagGate

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event site)

theorem identifierGate {start : Invocation} (entry : Entry start) (before : Cursor start)
    {size : Nat} (pc : before.cpu.pc = start.place.code + 344#64)
    (sizeReg : (before.cpu.reg 24).toNat = size) :
    ∃ after : Cursor start, Path start.place.code [site start.place.code 344 2, site start.place.code 346 4]
      before.machine after.machine ∧
      after.cpu.pc = start.place.code + BitVec.ofNat 64 (if size = 6 then 350 else 454) ∧
      (∀ r : Reg, r ≠ 5 → after.cpu.reg r = before.cpu.reg r) ∧
      after.memory = before.memory := by
  let l : AtRow 344 2 (.C_LI (6, .Regidx 5)) := ⟨rfl, rfl, rfl, rfl⟩
  let b : AtRow 346 4 (.BTYPE (108, .Regidx 5, .Regidx 24, .BNE)) := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨a, e0, v0, m0⟩ := liRow entry before 5 6 l pc
  have apc : a.cpu.pc = start.place.code + 346#64 := advancedPC (offset := 344) (width := 2) pc (by rw [v0]; rfl)
  have retained (r : Reg) (diff : r ≠ 5) : a.cpu.reg r = before.cpu.reg r := by
    rw [v0]
    change (before.cpu.put 5 6#64).reg r = _
    rw [reg_put, ite_eq_right diff]
    split
    · rename_i zero
      subst r
      exact (reg_zero before.cpu).symm
    · rfl
  have six : a.cpu.reg 5 = 6#64 := by rw [v0]; rfl
  have condition : branchTaken .BNE (a.cpu.reg 24) (a.cpu.reg 5) = decide (size ≠ 6) := by
    rw [six, retained 24 (by decide)]
    change (!(before.cpu.reg 24 == 6#64)) = _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]
    constructor
    · intro ne h
      apply ne
      apply BitVec.eq_of_toNat_eq
      rw [sizeReg, h]
      rfl
    · intro ne h
      apply ne
      rw [← sizeReg, h]
      rfl
  obtain ⟨out, e1, v1, m1⟩ := branchRow entry a 24 5 108 .BNE b apc
    (target := 454) (by decide +kernel) (by decide)
  refine ⟨out, Path.step e0 (Path.step e1 (.done _)), ?_, ?_, m1.trans m0⟩
  · rw [v1, condition]
    by_cases size = 6 <;> simp_all
  · intro r h
    rw [v1]
    exact retained r h

end Snappy.FrameUncompress.RISCV64
