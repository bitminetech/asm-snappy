import SnappyProofs.FrameUncompress.ARM64ChecksumResult
import SnappyProofs.FrameUncompress.ARM64ChecksumSetup
import SnappyProofs.FrameUncompress.EthLibFrame
import SnappyProofs.ARM64Memory

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open EthLib.Networking.Snappy

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

theorem lowHalfOfWord (mem : Memory) (a : Addr) :
    (mem.read64 a).truncate 32 = mem.read32 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, Memory.read64, Memory.read32,
    BitVec.toNat_append_eq_mul_add]
  have fit := (mem.read32 a).isLt
  simp only [Memory.read32, BitVec.toNat_append_eq_mul_add] at fit
  omega

theorem reloadDigest (mem : Memory) (a : Addr) (digest : BitVec 32) :
    (mem.write64 a (digest.zeroExtend 64)).read32 a = digest := by
  rw [← lowHalfOfWord, write64_read64_same]
  simp

theorem checksumWord (a b c d : UInt8) :
    (UInt32.ofNat (EthLib.Base.ByteOrder.ofLE #v[a,b,c,d])).toBitVec = packedHeader a b c d := by
  have endian : EthLib.Base.ByteOrder.ofLE #v[a,b,c,d] =
      a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat)) := by
    rw [EthLib.Base.ByteOrder.ofLE_eq_foldr]
    rfl
  rw [endian]
  apply BitVec.eq_of_toNat_eq
  have fit := (packedHeader a b c d).isLt
  simp only [packedHeader, BitVec.toNat_append_eq_mul_add, UInt8.toNat_toBitVec] at fit ⊢
  change (a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat))) % (2 ^ 32) = _
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem checksumReference {a b c d : UInt8} {bytes : List UInt8} :
    (verifyChecksum [a,b,c,d] bytes).mapError SnappyReference.frameRefusal =
      if packedHeader a b c d = (maskedCrc ⟨bytes.toArray⟩).toBitVec then .ok bytes
      else .error .checksum := by
  have expectedWord : (UInt32.ofNat (EthLib.Base.ByteOrder.ofLE [a,b,c,d].toArray.toVector)).toBitVec =
      packedHeader a b c d := checksumWord a b c d
  let supplied := UInt32.ofNat (EthLib.Base.ByteOrder.ofLE [a,b,c,d].toArray.toVector)
  let computed := maskedCrc ⟨bytes.toArray⟩
  have same : supplied = computed ↔ packedHeader a b c d = computed.toBitVec := by
    change supplied.toBitVec = packedHeader a b c d at expectedWord
    rw [← expectedWord, UInt32.eq_iff_toBitVec_eq]
  by_cases equal : supplied = computed
  · have packed := same.mp equal
    change (if supplied == computed then Except.ok bytes else Except.error (FrameError.checksumMismatch supplied computed)).mapError
      SnappyReference.frameRefusal = _
    simp [equal, packed, computed, Except.mapError]
  · have packed : ¬packedHeader a b c d = computed.toBitVec := fun eq => equal (same.mpr eq)
    change (if supplied == computed then Except.ok bytes else Except.error (FrameError.checksumMismatch supplied computed)).mapError
      SnappyReference.frameRefusal = _
    simp [equal, packed, computed, Except.mapError, SnappyReference.frameRefusal]

end Snappy.FrameUncompress.ARM64
