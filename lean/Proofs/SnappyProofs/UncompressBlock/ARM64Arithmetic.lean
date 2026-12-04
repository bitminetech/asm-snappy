import SnappyProofs.UncompressBlock.ARM64Live

namespace Snappy.UncompressBlock.ARM64

open Arm64

theorem subtract_word (left right : BitVec 64) :
    (AddWithCarry64 left (~~~right) true).1 = left - right := by
  apply BitVec.eq_of_toNat_eq
  simp only [AddWithCarry64, ite_true, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add,
    BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 65), BitVec.toNat_not, BitVec.toNat_ofNat,
    BitVec.toNat_sub]
  have l := left.isLt
  have r := right.isLt
  have sumBound : 2 ^ 64 - 1 - right.toNat + left.toNat < 2 ^ 65 := by omega
  have withCarryBound : 1 + (2 ^ 64 - 1 - right.toNat + left.toNat) < 2 ^ 65 := by omega
  rw [Nat.mod_eq_of_lt sumBound, Nat.mod_eq_of_lt withCarryBound]
  omega

theorem subtract_carry (left right : BitVec 64) :
    (AddWithCarry64 left (~~~right) true).2.c = decide (right.toNat ≤ left.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [AddWithCarry64, ite_true, BitVec.msb_eq_decide, BitVec.toNat_add,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 65),
    BitVec.toNat_not, BitVec.toNat_ofNat, decide_eq_true_eq]
  have l := left.isLt
  have r := right.isLt
  have sumBound : 2 ^ 64 - 1 - right.toNat + left.toNat < 2 ^ 65 := by omega
  have withCarryBound : 1 + (2 ^ 64 - 1 - right.toNat + left.toNat) < 2 ^ 65 := by omega
  rw [Nat.mod_eq_of_lt sumBound, Nat.mod_eq_of_lt withCarryBound]
  omega

theorem subtract_zero (left right : BitVec 64) :
    (AddWithCarry64 left (~~~right) true).2.z = (left == right) := by
  change ((AddWithCarry64 left (~~~right) true).1 == 0#64) = _
  rw [subtract_word]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  bv_omega

end Snappy.UncompressBlock.ARM64
