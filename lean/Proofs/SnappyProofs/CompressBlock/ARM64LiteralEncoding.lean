import SnappyProofs.CompressBlock.ARM64Header
import SnappyProofs.CompressBlock.ARM64LiteralBytes
import SnappyProofs.CompressBlock.WriteSpan

namespace Snappy.CompressBlock.ARM64
open Arm64 EthLib.Networking.Snappy

theorem byte_ofNat (x : Addr) :
    UInt8.ofBitVec (x.truncate 8) = UInt8.ofNat x.toNat := by
  cases x
  rfl

theorem half_low (x : Addr) :
    UInt8.ofBitVec ((x.truncate 16).extractLsb' 0 8) = UInt8.ofNat x.toNat := by
  rw [← byte_ofNat]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth]

theorem half_high (x : Addr) :
    UInt8.ofBitVec ((x.truncate 16).extractLsb' 8 8) = UInt8.ofNat (x.toNat / 256) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth]
  omega

/-- All assembly literal header forms emit the pinned EthLib header. -/
theorem literal_header_encoding (m : Memory) (dst minusOne : Addr)
    (bound : minusOne.toNat < 65536) :
    WriteSpan m (literalHeaderMemory m dst minusOne) dst (literalHeader (minusOne.toNat + 1)) ∧
    literalHeaderSize minusOne = BitVec.ofNat 64 (literalHeader (minusOne.toNat + 1)).length := by
  unfold literalHeaderMemory literalHeaderSize
  by_cases small : minusOne.toNat < 60
  · simp only [small, ite_true]
    have header : literalHeader (minusOne.toNat + 1) = [UInt8.ofNat (minusOne.toNat * 4)] := by
      unfold literalHeader
      simp only [Nat.add_sub_cancel, small, ite_true]
    have tag : UInt8.ofBitVec (tagByte minusOne) = UInt8.ofNat (minusOne.toNat * 4) := by
      apply UInt8.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      simp [tagByte, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, UInt8.toBitVec_ofNat]
      omega
    rw [header, ← tag]
    exact ⟨writeSpan_byte _ _ _, rfl⟩
  · have header := long_literal_header minusOne.toNat (by omega) bound
    simp only [small, ite_false, header, longLiteralMem]
    by_cases narrow : minusOne.toNat < 256
    · simp only [narrow, ite_true]
      refine ⟨?_, rfl⟩
      rw [← byte_ofNat]
      exact (writeSpan_byte m dst 240).append
        (writeSpan_byte (m.write8 dst 240) (dst + 1) (minusOne.truncate 8)) (by simp)
    · simp only [narrow, ite_false]
      refine ⟨?_, rfl⟩
      rw [← half_low, ← half_high]
      exact (writeSpan_byte m dst 244).append
        (writeSpan_half (m.write8 dst 244) (dst + 1) (minusOne.truncate 16)) (by simp)

/-- The literal copy writes the exact original payload in order and
leaves every raw cell beyond its destination span unchanged. -/
theorem literal_payload_encoding (m : Memory) (src dst : Addr) (n : Nat)
    (fits : n ≤ 2 ^ 64)
    (separated : ∀ i < n, ∀ j < n, src + BitVec.ofNat 64 i ≠ dst + BitVec.ofNat 64 j) :
    WriteSpan m (literalPayloadMemory m src dst n) dst (spanBytes m src n) := by
  have size : (spanBytes m src n).length = n := by simp [spanBytes]
  refine ⟨?_, ?_⟩
  · rw [size]
    unfold spanBytes
    apply congrArg List.ofFn
    funext i
    rw [literal_payload_exact _ _ _ _ fits separated i.val i.isLt]
  · intro a outside
    apply literal_payload_outside
    rwa [size] at outside

end Snappy.CompressBlock.ARM64
