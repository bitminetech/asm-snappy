import SnappyProofs.UncompressBlock.RISCV64FieldReference

namespace Snappy.UncompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar

theorem tag_shift_nat (tag : UInt8) (bits : Nat) :
    ((tag.toBitVec.zeroExtend 64) >>> bits).toNat = tag.toNat / 2 ^ bits := by
  have bounded := tag.toBitVec.isLt
  change tag.toNat < 2 ^ 8 at bounded
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change (tag.toBitVec.zeroExtend 64).toNat / 2 ^ bits = _
  rw [show (tag.toBitVec.zeroExtend 64).toNat = tag.toNat by
    simp [BitVec.zeroExtend]]

theorem copy_one_count (tag : UInt8) (kind : tag.toNat % 4 = 1) :
    ((tag.toBitVec.zeroExtend 64 >>> 2) &&& 7#64) + 4#64 =
      BitVec.ofNat 64 (copyTagLen tag.toNat) := by
  have bounded := tag.toBitVec.isLt
  change tag.toNat < 2 ^ 8 at bounded
  have mask : ((tag.toBitVec.zeroExtend 64 >>> 2) &&& 7#64).toNat = (tag.toNat / 4) % 8 := by
    rw [BitVec.toNat_and, tag_shift_nat, show (7#64).toNat = 2 ^ 3 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  rw [copyTagLen, ite_eq_left kind]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, mask, BitVec.toNat_ofNat]
  change ((tag.toNat / 4) % 8 + 4) % 2 ^ 64 = (4 + (tag.toNat / 4) % 8) % 2 ^ 64
  rw [Nat.add_comm 4]

theorem copy_one_offset (tag byte : UInt8) (kind : tag.toNat % 4 = 1) :
    (((tag.toBitVec.zeroExtend 64 >>> 5) <<< 8) ||| byte.toBitVec.zeroExtend 64) =
      BitVec.ofNat 64 (copyTagHigh tag.toNat + byte.toNat) := by
  have tagBound := tag.toBitVec.isLt
  change tag.toNat < 2 ^ 8 at tagBound
  have byteBound := byte.toBitVec.isLt
  change byte.toNat < 2 ^ 8 at byteBound
  rw [copyTagHigh, ite_eq_left kind]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, tag_shift_nat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : tag.toNat / 2 ^ 5 * 2 ^ 8 < 2 ^ 64),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change tag.toNat / 32 * 256 ||| (byte.toBitVec.zeroExtend 64).toNat = _
  have byteWord : (byte.toBitVec.zeroExtend 64).toNat = byte.toNat := by
    simp [BitVec.zeroExtend]
  rw [byteWord]
  simpa only [Nat.mul_comm (2 ^ 8)] using (Nat.two_pow_add_eq_or_of_lt byteBound (tag.toNat / 32)).symm

theorem copy_wide_count (tag : UInt8) (kind : tag.toNat % 4 ≠ 1) :
    (tag.toBitVec.zeroExtend 64 >>> 2) + 1#64 = BitVec.ofNat 64 (copyTagLen tag.toNat) := by
  rw [copyTagLen, ite_eq_right kind]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, tag_shift_nat, BitVec.toNat_ofNat]
  rfl

end Snappy.UncompressBlock.RISCV64
