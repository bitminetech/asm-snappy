import SnappyProofs.ReadLength.RISCV64Arithmetic
import SnappyProofs.ReadLength.Schedule

noncomputable section

namespace Snappy.ReadLength.RISCV64
open SnappyProofs.RISCV64Scalar

theorem combineNat (s : CPU) (group : Nat) (bound : group ≤ 4)
    (shift : (s.reg 15#5).toNat = 7 * group)
    (low : (s.reg 14#5).toNat < 2 ^ (7 * group)) :
    (s.reg 14#5 ||| newPayload s).toNat =
      (s.reg 14#5).toNat + ((s.reg 17#5).toNat % 128) * 2 ^ (7 * group) := by
  have masked : ((s.reg 15#5).setWidth 6).toNat = 7 * group := by
    rw [BitVec.toNat_setWidth, shift]
    exact Nat.mod_eq_of_lt (by omega)
  have digitMask : (127 : Addr) = 0x7f#64 := by decide +kernel
  change (s.reg 14#5 ||| ((s.reg 17#5 &&& (127 : Addr)) <<< ((s.reg 15#5).setWidth 6).toNat)).toNat = _
  rw [masked, digitMask]
  exact Snappy.ReadLength.combine_value _ _ group bound low

theorem nextValueBound (s : CPU) (group : Nat) (bound : group ≤ 4)
    (shift : (s.reg 15#5).toNat = 7 * group)
    (low : (s.reg 14#5).toNat < 2 ^ (7 * group)) :
    (s.reg 14#5 ||| newPayload s).toNat < 2 ^ (7 * (group + 1)) := by
  rw [combineNat s group bound shift low]
  have digit : (s.reg 17#5).toNat % 128 < 128 := Nat.mod_lt _ (by decide)
  rcases (show group = 0 ∨ group = 1 ∨ group = 2 ∨ group = 3 ∨ group = 4 by omega)
    with rfl | rfl | rfl | rfl | rfl <;> simp at low ⊢ <;> omega

end Snappy.ReadLength.RISCV64
