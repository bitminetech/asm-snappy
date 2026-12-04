import SnappyProofs.UncompressBlock.ARM64Live

namespace Snappy.UncompressBlock.ARM64

open Arm64

theorem add_word (left right : BitVec 64) :
    (AddWithCarry64 left right false).1 = left + right := by
  apply BitVec.eq_of_toNat_eq
  simp only [AddWithCarry64, Bool.false_eq_true, ite_false, BitVec.zero_add, BitVec.truncate_eq_setWidth,
    BitVec.toNat_add, BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 65), BitVec.toNat_setWidth]
  have l := left.isLt
  have r := right.isLt
  rw [Nat.mod_eq_of_lt (show right.toNat + left.toNat < 2 ^ 65 by omega), Nat.add_comm]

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

theorem subtract_word32 (left right : BitVec 32) :
    (AddWithCarry32 left (~~~right) true).1 = left - right := by
  apply BitVec.eq_of_toNat_eq
  simp only [AddWithCarry32, ite_true, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add,
    BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 33), BitVec.toNat_not, BitVec.toNat_ofNat,
    BitVec.toNat_sub]
  have l := left.isLt
  have r := right.isLt
  have sumBound : 2 ^ 32 - 1 - right.toNat + left.toNat < 2 ^ 33 := by omega
  have withCarryBound : 1 + (2 ^ 32 - 1 - right.toNat + left.toNat) < 2 ^ 33 := by omega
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

theorem subtract_carry32 (left right : BitVec 32) :
    (AddWithCarry32 left (~~~right) true).2.c = decide (right.toNat ≤ left.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [AddWithCarry32, ite_true, BitVec.msb_eq_decide, BitVec.toNat_add,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 33),
    BitVec.toNat_not, BitVec.toNat_ofNat, decide_eq_true_eq]
  have l := left.isLt
  have r := right.isLt
  have sumBound : 2 ^ 32 - 1 - right.toNat + left.toNat < 2 ^ 33 := by omega
  have withCarryBound : 1 + (2 ^ 32 - 1 - right.toNat + left.toNat) < 2 ^ 33 := by omega
  rw [Nat.mod_eq_of_lt sumBound, Nat.mod_eq_of_lt withCarryBound]
  omega

theorem subtract_zero (left right : BitVec 64) :
    (AddWithCarry64 left (~~~right) true).2.z = (left == right) := by
  change ((AddWithCarry64 left (~~~right) true).1 == 0#64) = _
  rw [subtract_word]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  bv_omega

theorem subtract_zero32 (left right : BitVec 32) :
    (AddWithCarry32 left (~~~right) true).2.z = (left == right) := by
  change ((AddWithCarry32 left (~~~right) true).1 == 0#32) = _
  rw [subtract_word32]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  bv_omega

end Snappy.UncompressBlock.ARM64
