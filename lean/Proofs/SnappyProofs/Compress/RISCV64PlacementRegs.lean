import SnappyProofs.Compress.RISCV64Registers

namespace Snappy.Compress.RISCV64

open SnappyProofs.RISCV64Scalar

structure SuccessRegisters (p : Placement) (cpu : CPU) : Prop where
  stack : cpu.reg 2 = p.stackBase
  payload : cpu.reg 9 = p.payload.base
  count : cpu.reg 18 = BitVec.ofNat 64 p.bytes.length
  scratch : cpu.reg 19 = p.scratch.base
  output : cpu.reg 20 = p.output.base

abbrev StableRegister (r : Reg) : Prop :=
  r = 3#5 ∨ r = 4#5 ∨ r = 8#5 ∨ 25 ≤ r.toNat ∧ r.toNat ≤ 27

def Untouched (before after : CPU) : Prop :=
  ∀ r, StableRegister r → after.reg r = before.reg r

def changedRegisters : List Reg := [0, 1, 2, 5, 6, 7, 9, 10, 11, 12, 18, 19, 20, 21, 22, 23, 24]

theorem stableApart {r d : Reg} (stable : StableRegister r) (changed : d ∈ changedRegisters) : r ≠ d := by
  intro same
  subst d
  exact (by decide +kernel : ∀ r : Reg, StableRegister r → r ∉ changedRegisters) r stable changed

theorem stablePreserved {r : Reg} (stable : StableRegister r) : Encoder.Preserved r := by
  unfold Encoder.Preserved
  rcases stable with rfl | rfl | rfl | bound
  · decide
  · decide
  · decide
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨by omega, bound.2⟩)))))

theorem Untouched.trans {a b c : CPU} (left : Untouched a b) (right : Untouched b c) :
    Untouched a c := fun r stable => (right r stable).trans (left r stable)

end Snappy.Compress.RISCV64
