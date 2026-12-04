import SnappyProofs.FrameCompress.RISCV64Prologue

noncomputable section

namespace Snappy.FrameCompress.RISCV64
open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64

def FixedReg (r : Reg) : Prop := r ∈ ([3,4,8,25,26,27] : List Reg)

instance (r : Reg) : Decidable (FixedReg r) := by unfold FixedReg; infer_instance

def FixedRegs (before after : CPU) : Prop := ∀ r, FixedReg r → after.reg r = before.reg r

theorem FixedRegs.trans {a b c : CPU} (x : FixedRegs a b) (y : FixedRegs b c) : FixedRegs a c :=
  fun r h => (y r h).trans (x r h)

theorem FixedReg.ne {r : Reg} (fixed : FixedReg r) {n : Reg} (clobbered : ¬FixedReg n) : r ≠ n :=
  fun eq => clobbered (eq ▸ fixed)

theorem FixedReg.preserved {r : Reg} (fixed : FixedReg r) : Encoder.Preserved r :=
  (by decide +kernel : ∀ r : Reg, FixedReg r → (r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨
    18 ≤ r.toNat ∧ r.toNat ≤ 27)) r fixed

theorem preservedClasses {r : Reg} (keep : Encoder.Preserved r) : (r = 2#5 ∨ r ∈ preservedWords) ∨ FixedReg r :=
  (by decide +kernel : ∀ r : Reg,
    (r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ 18 ≤ r.toNat ∧ r.toNat ≤ 27) →
      (r = 2#5 ∨ r ∈ preservedWords) ∨ FixedReg r) r keep

end Snappy.FrameCompress.RISCV64
