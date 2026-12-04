import SnappyProofs.CompressBlock.X86_64TagEncoding
import SnappyProofs.CompressBlock.X86_64CopyFinalOne
import SnappyProofs.CompressBlock.X86_64CopyFinalTwo

namespace Snappy.CompressBlock.X86_64

open X86 EthLib.Networking.Snappy

theorem copyTwoTagVal_ref (len : Val) (lo : 4 ≤ len.toNat) (hi : len.toNat ≤ 64) :
    (copyTwoTagVal len).toNat = copyTwoTag len.toNat := by
  have order : (1 : Val) ≤ len := by rw [BitVec.le_def]; exact Nat.le_trans (by decide) lo
  have minus : (len - 1#64).toNat = len.toNat - 1 := BitVec.toNat_sub_of_le order
  have fit : (len.toNat - 1) <<< 2 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega
  change (((len - 1#64) <<< (2 : Nat)) ||| 2#64).toNat = _
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, minus, Nat.mod_eq_of_lt fit]
  rfl

theorem copyOneTagVal_ref (dist len : Val) (lo : 4 ≤ len.toNat) (hi : len.toNat ≤ 11) (short : dist.toNat < 2048) :
    (copyOneTagVal dist len).toNat = copyOneTag dist.toNat len.toNat := by
  have order : (4 : Val) ≤ len := by rw [BitVec.le_def]; exact lo
  have minus : (len - 4#64).toNat = len.toNat - 4 := BitVec.toNat_sub_of_le order
  have fitLen : (len.toNat - 4) <<< 2 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega
  have fitDist : (dist.toNat >>> 8) <<< 5 < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  change ((((dist >>> (8 : Nat)) <<< (5 : Nat)) ||| ((len - 4#64) <<< (2 : Nat))) ||| 1#64).toNat = _
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, minus, Nat.mod_eq_of_lt fitLen,
    Nat.mod_eq_of_lt fitDist]
  rfl

theorem copyOneMemory_ref (m : Mem) (dst dist len : Val)
    (lo : 4 ≤ len.toNat) (hi : len.toNat ≤ 11) (short : dist.toNat < 2048) :
    WriteSpan m (twoTagMemory m dst (copyOneTagVal dist len) dist) dst (copyOne dist.toNat len.toNat) := by
  have stored := twoTagMemory_span m dst (copyOneTagVal dist len) dist
  have low : UInt8.ofNat (dist.toNat % 256) = UInt8.ofNat dist.toNat := by
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    simp
  rw [copyOneTagVal_ref dist len lo hi short, ← low, copy_one_element _ _ hi] at stored
  exact stored

end Snappy.CompressBlock.X86_64
