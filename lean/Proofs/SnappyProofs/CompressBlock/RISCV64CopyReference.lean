import SnappyProofs.CompressBlock.RISCV64CopyFinalOne
import SnappyProofs.CompressBlock.RISCV64CopyFinalTwo
import SnappyProofs.CompressBlock.RISCV64CopyChunks
import SnappyProofs.CompressBlock.CopyTags
import EthLib.Networking.Proofs.Snappy.Encode

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open EthLib.Networking.Snappy EthLib.Networking.Proofs.Snappy.Encode

private theorem lowByte (n : Addr) :
    UInt8.ofBitVec (n.setWidth 8) = UInt8.ofNat (n.toNat % 256) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

private theorem highByte (n : Addr) :
    UInt8.ofBitVec ((n >>> 8).setWidth 8) = UInt8.ofNat (n.toNat / 256) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem twoTagWrite (len : Addr) (lo : 4 ≤ len.toNat) (hi : len.toNat ≤ 64) :
    UInt8.ofBitVec (twoTag len) = UInt8.ofNat (copyTwoTag len.toNat) := by
  have order : (1#64 : Addr) ≤ len := by rw [BitVec.le_def]; change 1 ≤ len.toNat; omega
  have minus : (len - 1#64).toNat = len.toNat - 1 := BitVec.toNat_sub_of_le order
  have fit : (len.toNat - 1) <<< 2 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp only [twoTag, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
    BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.add_neg_eq_sub, minus, Nat.mod_eq_of_lt fit]
  rfl

private theorem oneTagWrite (len dist : Addr) (lo : 4 ≤ len.toNat) (hi : len.toNat ≤ 11)
    (short : dist.toNat < 2048) :
    UInt8.ofBitVec (oneTag len dist) = UInt8.ofNat (copyOneTag dist.toNat len.toNat) := by
  have order : (4#64 : Addr) ≤ len := by rw [BitVec.le_def]; exact lo
  have minus : (len - 4#64).toNat = len.toNat - 4 := BitVec.toNat_sub_of_le order
  have fitLen : (len.toNat - 4) <<< 2 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega
  have fitDist : (dist.toNat >>> 8) <<< 5 < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp only [oneTag, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
    BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.add_neg_eq_sub, minus,
    Nat.mod_eq_of_lt fitLen, Nat.mod_eq_of_lt fitDist]
  rfl

theorem finalTwoBytes_ref (len dist : Addr) (lo : 4 ≤ len.toNat) (hi : len.toNat ≤ 64) :
    twoBytes (twoTag len) dist = copyTwo dist.toNat len.toNat := by
  unfold twoBytes
  rw [twoTagWrite len lo hi, lowByte, highByte, copy_two_element]

theorem finalOneBytes_ref (len dist : Addr) (lo : 4 ≤ len.toNat) (hi : len.toNat ≤ 11)
    (short : dist.toNat < 2048) :
    oneBytes (oneTag len dist) dist = copyOne dist.toNat len.toNat := by
  unfold oneBytes
  rw [oneTagWrite len dist lo hi short, lowByte, copy_one_element _ _ hi]

theorem chunkBytes_ref (gate : CopyGate) (dist : Addr) :
    twoBytes (gate.tag.setWidth 8) dist = copyTwo dist.toNat gate.payload := by
  unfold twoBytes
  rw [lowByte, highByte, ← copy_two_element]
  cases gate <;> rfl

def copiesBytes (offset length : Nat) : List UInt8 :=
  (emitCopies offset ByteArray.empty length).data.toList

theorem copiesBytes_step (offset length : Nat) (positive : 0 < length) :
    copiesBytes offset length =
      let chunk := if 68 ≤ length then 64 else if 64 < length then 60 else length
      copyElement offset chunk ++ copiesBytes offset (length - chunk) := by
  unfold copiesBytes
  rw [emitCopies, ite_eq_right (by omega : length ≠ 0)]
  simp only [maxCopyLength]
  rw [toList_emitCopies]
  simp <;> rfl

theorem copiesBytes_final (offset length : Nat) (positive : 0 < length) (fits : length ≤ 64) :
    copiesBytes offset length = copyElement offset length := by
  rw [copiesBytes_step offset length positive]
  simp [show ¬68 ≤ length by omega, show ¬64 < length by omega, copiesBytes, emitCopies]

theorem copiesBytes_chunk (offset length : Nat) (full : 68 ≤ length) :
    copiesBytes offset length = copyTwo offset 64 ++ copiesBytes offset (length - 64) := by
  rw [copiesBytes_step offset length (by omega)]
  simp [full, copyElement]

theorem copiesBytes_split (offset length : Nat) (large : 64 < length) (under : length < 68) :
    copiesBytes offset length = copyTwo offset 60 ++ copiesBytes offset (length - 60) := by
  rw [copiesBytes_step offset length (by omega)]
  simp [show ¬68 ≤ length by omega, large, copyElement]

end Snappy.CompressBlock.RISCV64
