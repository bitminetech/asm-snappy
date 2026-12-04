import SnappyProofs.ReadLength.RISCV64ScalarSteps

noncomputable section

namespace Snappy.ReadLength.RISCV64
open SnappyProofs.RISCV64Scalar

/-- GPRs outside the routine's explicit argument/result and scratch writes.
This includes sp, gp, tp, all psABI s-registers and the return link. -/
def PreservedRegister (r : Reg) : Prop :=
  r ≠ 5#5 ∧ r ≠ 6#5 ∧ r ≠ 10#5 ∧ r ≠ 12#5 ∧ r ≠ 13#5 ∧
  r ≠ 14#5 ∧ r ≠ 15#5 ∧ r ≠ 16#5 ∧ r ≠ 17#5

def RegisterFrame (entry after : CPU) : Prop :=
  ∀ r, PreservedRegister r → after.reg r = entry.reg r

theorem RegisterFrame.refl (s : CPU) : RegisterFrame s s := fun _ _ => rfl

theorem RegisterFrame.write {entry before : CPU} (frame : RegisterFrame entry before)
    (bytes : Nat) (d : Reg) (value : Addr) (scratch : ¬PreservedRegister d) :
    RegisterFrame entry (afterWriteView before bytes d value) := by
  intro r isSaved
  have different : r ≠ d := fun eq => scratch (eq ▸ isSaved)
  change (before.put d value).reg r = _
  rw [reg_put]
  by_cases zero : r = 0
  · subst r
    exact (reg_zero entry).symm
  · rw [ite_eq_right zero, ite_eq_right different]
    exact frame r isSaved

end Snappy.ReadLength.RISCV64
