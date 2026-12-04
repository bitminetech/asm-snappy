import SnappyProofs.CompressBlock.ARM64CopyLoop
import SnappyProofs.CompressBlock.ARM64FinalCopyMode
import SnappyProofs.CompressBlock.ARM64LiteralEncoding

namespace Snappy.CompressBlock.ARM64
open Arm64 EthLib.Networking.Snappy

theorem fixed_copy_encoding (m : Memory) (dst offset : Addr) (length : Nat) (tag : BitVec 8)
    (tagByte : UInt8.ofBitVec tag = UInt8.ofNat (copyTwoTag length)) :
    WriteSpan m (fixedCopyMemory m dst offset tag) dst (copyTwo offset.toNat length) := by
  have body := (writeSpan_byte m dst tag).append
    (writeSpan_half (m.write8 dst tag) (dst + 1) (offset.truncate 16)) (by simp)
  rw [tagByte, half_low, half_high] at body
  have low : UInt8.ofNat offset.toNat = UInt8.ofNat (offset.toNat % 256) := by
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    simp
  simp only [List.cons_append, List.nil_append, low, copy_two_element] at body
  exact body

/-- Final assembly copy bytes equal the EthLib-selected shortest form
for every valid remaining length and offset. -/
theorem final_copy_encoding (m : Memory) (dst offset len : Addr)
    (minimum : 4 ≤ len.toNat) (maximum : len.toNat ≤ 64) :
    WriteSpan m (finalCopyMemory m dst offset len) dst (copyElement offset.toNat len.toNat) ∧
    finalCopyCursor dst offset len = dst + BitVec.ofNat 64 (copyElement offset.toNat len.toNat).length := by
  have mode : shortCopy offset len ↔
      4 ≤ len.toNat ∧ len.toNat ≤ 11 ∧ offset.toNat < copyOneOffsetBound := by
    unfold shortCopy copyOneOffsetBound
    omega
  by_cases short : shortCopy offset len
  · have below : len.toNat ≤ 11 := by have h := short.1; omega
    have proof := (writeSpan_byte m dst ((copyOneTagWord offset len).truncate 8)).append
      (writeSpan_byte (m.write8 dst ((copyOneTagWord offset len).truncate 8)) (dst + 1)
        (offset.truncate 8)) (by simp)
    rw [byte_ofNat, byte_ofNat, copyOneTagWord_ref _ _ minimum below short.2] at proof
    have low : UInt8.ofNat offset.toNat = UInt8.ofNat (offset.toNat % 256) := by
      apply UInt8.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      simp
    simp only [List.cons_append, List.nil_append, low, copy_one_element _ _ below] at proof
    unfold finalCopyMemory finalCopyCursor copyElement
    rw [ite_eq_left short, ite_eq_left short, ite_eq_left (mode.mp short)]
    exact ⟨proof, rfl⟩
  · have tag : UInt8.ofBitVec ((copyTwoTagWord len).truncate 8) = UInt8.ofNat (copyTwoTag len.toNat) := by
      rw [byte_ofNat, copyTwoTagWord_ref _ (by omega) maximum]
    unfold finalCopyMemory finalCopyCursor copyElement
    rw [ite_eq_right short, ite_eq_right short, ite_eq_right (fun fit => short (mode.mpr fit))]
    exact ⟨fixed_copy_encoding m dst offset len.toNat _ tag, rfl⟩

end Snappy.CompressBlock.ARM64
