import SnappyProofs.UncompressBlock.RISCV64Wide
import EthLib.Base.Proofs.ByteOrder
import SnappyProofs.UncompressBlock.EthLibElements

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
private def packedLength : (bytes : List UInt8) → BitVec (8 * bytes.length)
  | [] => 0
  | byte :: rest =>
    (packedLength rest ++ byte.toBitVec).cast (by simp [Nat.mul_succ])

private def lengthBits (bytes : List UInt8) : BitVec 64 := (packedLength bytes).setWidth 64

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

private theorem length_bits_snoc (bytes : List UInt8) (byte : UInt8) :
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

private theorem length_bits_nat (bytes : List UInt8) (fits : bytes.length ≤ 8) :
    (lengthBits bytes).toNat = EthLib.Base.ByteOrder.ofLE bytes.toArray.toVector := by
  rw [lengthBits, BitVec.toNat_setWidth, packed_length_nat, ← EthLib.Base.ByteOrder.ofLE_toVector]
  apply Nat.mod_eq_of_lt
  have present := EthLib.Base.ByteOrder.ofLE_lt bytes.toArray.toVector
  simpa only [List.size_toArray, show (2 : Nat) ^ 64 = 256 ^ 8 by decide] using
    (Nat.lt_of_lt_of_le present (Nat.pow_le_pow_right (by decide) (show bytes.toArray.size ≤ 8 by simpa using fits)))


private theorem packInput_reference (input : List UInt8) (size start : Nat) (first : List UInt8)
    (available : start + size ≤ input.length) :
    packInput input size start first.length (lengthBits first) =
      lengthBits (first ++ (input.drop start).take size) := by
  induction size generalizing start first with
  | zero => simp [packInput]
  | succ n ih =>
    have read : start < input.length := by omega
    let byte := input[start]'read
    have drop : input.drop start = byte :: input.drop (start + 1) := by
      rw [← List.getElem_cons_drop read]
    have num : (first ++ [byte]).length = first.length + 1 := by simp
    rw [show n + 1 = Nat.succ n by rfl, packInput, List.getElem?_eq_getElem read]
    change packInput input n (start + 1) (first.length + 1)
      (lengthBits first ||| (byte.toBitVec.zeroExtend 64 <<< (8 * first.length))) = _
    rw [← length_bits_snoc, ← num, ih _ _ (by omega), drop]
    simp [List.append_assoc]

theorem field_of_input (input : List UInt8) (width start : Nat) (fits : width ≤ 4)
    (available : start + width ≤ input.length) :
    (packInput input width start 0 0).toNat = fieldValue (input.drop start) width := by
  have packed := packInput_reference input width start [] available
  change packInput input width start 0 0 = _ at packed
  rw [packed]
  exact length_bits_nat _ (by simp; omega)

theorem packInput_fits (input : List UInt8) (width start : Nat) (fits : width ≤ 4)
    (available : start + width ≤ input.length) :
    (packInput input width start 0 0).toNat < 2 ^ 32 := by
  rw [field_of_input input width start fits available]
  unfold fieldValue
  have bounded := EthLib.Base.ByteOrder.ofLE_lt ((input.drop start).take width).toArray.toVector
  exact Nat.lt_of_lt_of_le bounded (by
    rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide]
    apply Nat.pow_le_pow_right (by decide)
    simp
    omega)

end Snappy.UncompressBlock.RISCV64
