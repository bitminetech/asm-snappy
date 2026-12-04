import SnappyProofs.UncompressBlock.ARM64LongLength
import EthLib.Base.Proofs.ByteOrder

namespace Snappy.UncompressBlock.ARM64

private def packedLength : (bytes : List UInt8) → BitVec (8 * bytes.length)
  | [] => 0
  | byte :: rest =>
    (packedLength rest ++ byte.toBitVec).cast (by simp [Nat.mul_succ])

def lengthBits (bytes : List UInt8) : BitVec 64 := (packedLength bytes).setWidth 64

private theorem packed_length_nat (bytes : List UInt8) :
    (packedLength bytes).toNat = bytes.foldr (fun byte size => byte.toNat + 256 * size) 0 := by
  induction bytes with
  | nil => rfl
  | cons byte rest ih =>
    simp only [packedLength, BitVec.toNat_cast, BitVec.toNat_append_eq_mul_add, ih, List.foldr_cons]
    change rest.foldr (fun byte size => byte.toNat + 256 * size) 0 * 256 + byte.toNat = _
    ac_rfl

private theorem length_fold_init (bytes : List UInt8) (top : Nat) :
    bytes.foldr (fun byte size => byte.toNat + 256 * size) top =
      bytes.foldr (fun byte size => byte.toNat + 256 * size) 0 + 256 ^ bytes.length * top := by
  induction bytes with
  | nil => simp
  | cons byte rest ih =>
    simp only [List.foldr_cons, ih, Nat.mul_add, List.length_cons, Nat.pow_succ]
    ac_rfl

theorem length_bits_snoc (bytes : List UInt8) (byte : UInt8) :
    lengthBits (bytes ++ [byte]) = lengthBits bytes ||| (byte.toBitVec.zeroExtend 64 <<< (8 * bytes.length)) := by
  have packed : (packedLength (bytes ++ [byte])).toNat = (byte.toBitVec ++ packedLength bytes).toNat := by
    rw [packed_length_nat, BitVec.toNat_append_eq_mul_add, packed_length_nat,
      List.foldr_append, length_fold_init]
    simp only [List.foldr_cons, List.foldr_nil, Nat.mul_zero, Nat.add_zero]
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
    ac_rfl
  have wide : lengthBits (bytes ++ [byte]) = (byte.toBitVec ++ packedLength bytes).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    simpa only [lengthBits, BitVec.toNat_setWidth] using congrArg (· % 2 ^ 64) packed
  rw [wide, BitVec.setWidth_append_eq_shiftLeft_setWidth_or, BitVec.or_comm]
  rfl

theorem length_bits_nat (bytes : List UInt8) (fits : bytes.length ≤ 8) :
    (lengthBits bytes).toNat = EthLib.Base.ByteOrder.ofLE bytes.toArray.toVector := by
  rw [lengthBits, BitVec.toNat_setWidth, packed_length_nat, ← EthLib.Base.ByteOrder.ofLE_toVector]
  apply Nat.mod_eq_of_lt
  have present := EthLib.Base.ByteOrder.ofLE_lt bytes.toArray.toVector
  simpa only [List.size_toArray, show (2 : Nat) ^ 64 = 256 ^ 8 by decide] using
    (Nat.lt_of_lt_of_le present (Nat.pow_le_pow_right (by decide) (show bytes.toArray.size ≤ 8 by simpa using fits)))

end Snappy.UncompressBlock.ARM64
