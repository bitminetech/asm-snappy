import EthLib.Base.Proofs.ByteOrder
import SnappyProofs.CompressBlock.X86_64WriteSpan
import SnappyProofs.CompressBlock.X86_64TagPair
import SnappyProofs.CompressBlock.CopyTags

namespace Snappy.CompressBlock.X86_64

open X86 EthLib.Networking.Snappy

theorem low_uint8 (n : Val) : UInt8.ofBitVec (n.setWidth 8) = UInt8.ofNat n.toNat := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

theorem high_uint8 (n : Val) :
    UInt8.ofBitVec ((n >>> (8 : Nat)).setWidth 8) = UInt8.ofNat (n.toNat / 256) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem twoTagMemory_span (m : Mem) (dst tag value : Val) :
    WriteSpan m (twoTagMemory m dst tag value) dst [UInt8.ofNat tag.toNat, UInt8.ofNat value.toNat] := by
  have a := WriteSpan.byte m dst (tag.setWidth 8)
  have b := WriteSpan.byte (m.write dst (tag.setWidth 8)) (dst + 1) (value.setWidth 8)
  have result := a.append b (by simp)
  simpa only [twoTagMemory, List.cons_append, List.nil_append, low_uint8] using result

theorem copyTwoMemory_span (m : Mem) (dst tag value : Val) :
    WriteSpan m (copyTwoMemory m dst tag value) dst
      [UInt8.ofNat tag.toNat, UInt8.ofNat value.toNat, UInt8.ofNat (value.toNat / 256)] := by
  have prior := twoTagMemory_span m dst tag value
  have last := WriteSpan.byte (twoTagMemory m dst tag value) (dst + 2) ((value >>> (8 : Nat)).setWidth 8)
  have result := prior.append last (by simp)
  simpa only [copyTwoMemory, twoTagMemory, List.cons_append, List.nil_append, high_uint8] using result

theorem copyTwoMemory_ref (m : Mem) (dst tag distance : Val) (length : Nat)
    (byte : UInt8.ofNat tag.toNat = UInt8.ofNat (copyTwoTag length)) :
    WriteSpan m (copyTwoMemory m dst tag distance) dst (copyTwo distance.toNat length) := by
  have result := copyTwoMemory_span m dst tag distance
  have low : UInt8.ofNat (distance.toNat % 256) = UInt8.ofNat distance.toNat := by
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    simp
  rw [byte, ← low, copy_two_element] at result
  exact result

/-- All three literals use the pinned EthLib header on lengths at most
65536. The returned list determines the exact output cursor advance. -/
theorem literal_header_three_forms (minusOne : Nat) (fits : minusOne < 65536) :
    literalHeader (minusOne + 1) =
      if minusOne < 60 then [UInt8.ofNat (minusOne * 4)]
      else if minusOne < 256 then [240, UInt8.ofNat minusOne]
      else [244, UInt8.ofNat minusOne, UInt8.ofNat (minusOne / 256)] := by
  unfold literalHeader
  rw [show minusOne + 1 - 1 = minusOne by omega]
  by_cases short : minusOne < 60
  · simp only [short, ite_true]
  · simp only [short, ite_false]
    by_cases narrow : minusOne < 256
    · have width : literalLengthBytes minusOne = 1 := by
        unfold literalLengthBytes
        exact ite_eq_left narrow
      rw [width, ite_eq_left narrow]
      change UInt8.ofNat ((59 + 1) * 4) :: (EthLib.Base.ByteOrder.toLE (0 + 1) minusOne).toList = _
      rw [EthLib.Base.ByteOrder.toList_toLE_succ]
      rfl
    · have width : literalLengthBytes minusOne = 2 := by
        unfold literalLengthBytes
        rw [ite_eq_right narrow, ite_eq_left fits]
      rw [width, ite_eq_right narrow]
      change UInt8.ofNat ((59 + 2) * 4) :: (EthLib.Base.ByteOrder.toLE (1 + 1) minusOne).toList = _
      rw [EthLib.Base.ByteOrder.toList_toLE_succ]
      rfl

end Snappy.CompressBlock.X86_64
