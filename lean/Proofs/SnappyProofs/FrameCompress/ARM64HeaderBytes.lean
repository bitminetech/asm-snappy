import SnappyProofs.FrameCompress.ARM64ChunkHeader
import SnappyProofs.FrameCompress.EthLibEncoding
import SnappyProofs.FrameCompress.ARM64Stores

namespace Snappy.FrameCompress.ARM64

open Arm64
open EthLib.Base EthLib.Networking.Snappy

private theorem getLE (i : Nat) (width value : Nat) (within : i < width) :
    ((ByteOrder.toLE width value).toList[i]'(by simpa using within)) = UInt8.ofNat (value / 256 ^ i) := by
  simp [ByteOrder.toLE_eq_div]

def chunkHeader (raw : Bool) (length : Nat) : List UInt8 :=
  (if raw then uncompressedType else compressedType) :: (ByteOrder.toLE 3 (length + 4)).toList

@[simp] theorem chunkHeader_length (raw : Bool) (length : Nat) :
    (chunkHeader raw length).length = 4 := by simp [chunkHeader]

private theorem tagByte (raw : Bool) (length : Addr) :
    (chunkHeaderWord raw length).extractLsb' 0 8 =
      (if raw then uncompressedType else compressedType).toBitVec := by
  cases raw <;> apply BitVec.eq_of_getLsbD_eq <;> intro i within <;>
    simp only [chunkHeaderWord, Bool.false_eq_true, ite_false, ite_true, BitVec.getLsbD_extractLsb',
      Nat.zero_add, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, within, decide_true, Bool.true_and,
      Bool.not_true, Bool.and_false, uncompressedType, compressedType] <;>
    rfl

private theorem sizeByte (raw : Bool) (length : Addr) (i : Fin 3) :
    (chunkHeaderWord raw length).extractLsb' (8 * (i.val + 1)) 8 =
      (length + 4#64).extractLsb' (8 * i.val) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j within
  have bit : 8 * (i.val + 1) + j < 64 := by have := i.isLt; omega
  have high : ¬8 * (i.val + 1) + j < 8 := by omega
  have offset : 8 * (i.val + 1) + j - 8 = 8 * i.val + j := by omega
  have zero : (1#64).getLsbD (8 * (i.val + 1) + j) = false := by
    simp
  cases raw <;>
    simp only [chunkHeaderWord, Bool.false_eq_true, ite_false, ite_true, BitVec.getLsbD_extractLsb',
      within, decide_true, Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      bit, high, decide_false, Bool.not_false, offset, zero, BitVec.getLsbD_zero, Bool.or_false]

private theorem extractByte_eq_nat (value : Addr) (i : Nat) :
    value.extractLsb' (8 * i) 8 = (UInt8.ofNat (value.toNat / 256 ^ i)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  change (value.extractLsb' (8 * i) 8).toNat = (BitVec.ofNat 8 (value.toNat / 256 ^ i)).toNat
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem chunkHeader_byte (raw : Bool) (length : Addr) (fits : length.toNat + 4 < 2 ^ 64)
    (i : Nat) (within : i < 4) :
    (chunkHeaderWord raw length).extractLsb' (8 * i) 8 =
      ((chunkHeader raw length.toNat)[i]'(by simpa using within)).toBitVec := by
  cases i with
  | zero => simpa [chunkHeader] using tagByte raw length
  | succ i =>
    have ready : i < 3 := by omega
    rw [sizeByte raw length ⟨i, ready⟩]
    rw [extractByte_eq_nat]
    have word : (length + 4#64).toNat = length.toNat + 4 := by
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt fits
    rw [word]
    exact (congrArg UInt8.toBitVec (getLE i 3 (length.toNat + 4) ready)).symm

theorem digest_byte (data : List UInt8) (i : Nat) (within : i < 4) :
    ((maskedCrc ⟨data.toArray⟩).toBitVec.zeroExtend 64).extractLsb' (8 * i) 8 =
      ((Snappy.FrameCompress.checksumBytes data)[i]'(by simpa using within)).toBitVec := by
  rw [extractByte_eq_nat]
  have value := (congrArg UInt8.toBitVec (getLE i 4 (maskedCrc ⟨data.toArray⟩).toNat within)).symm
  simpa [Snappy.FrameCompress.checksumBytes] using value

private theorem readWrittenByte (memory : Memory) (readAt writeAt : Addr) (value : BitVec 8) :
    (memory.write8 writeAt value).read8 readAt =
      if readAt = writeAt then value else memory.read8 readAt := by
  by_cases same : readAt = writeAt <;> simp [Memory.read8, Memory.write8, same]

theorem low_extract (value : Addr) (start : Nat) (within : start + 8 ≤ 32) :
    ((value.setWidth 32).zeroExtend 64).extractLsb' start 8 = value.extractLsb' start 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j small
  simp [BitVec.zeroExtend, small, show start + j < 32 by omega, show start + j < 64 by omega]

theorem wordStore_byte (memory : Memory) (address value : Addr) (i : Nat) (within : i < 4) :
    (memory.writeSized .W32 address value).read8 (address + BitVec.ofNat 64 i) =
      value.extractLsb' (8 * i) 8 := by
  have bits : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases bits with rfl | rfl | rfl | rfl <;>
    simp [Memory.writeSized, Memory.write32, readWrittenByte]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j small
    simp [small]
    intro _
    omega

theorem chunkHeader_written (memory : Memory) (address word digest : Addr) (i : Nat) (within : i < 4) :
    ((memory.writeSized .W32 address word).writeSized .W32 (address + 4#64) digest).read8
      (address + BitVec.ofNat 64 i) = word.extractLsb' (8 * i) 8 := by
  have outside : ∀ lane < (MemWidth.W32).bytes,
      address + BitVec.ofNat 64 i ≠ address + 4#64 + BitVec.ofNat 64 lane := by
    intro j hj same
    change j < 4 at hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at same
    have numbers := congrArg BitVec.toNat ((BitVec.add_right_inj address).mp same)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at numbers
    omega
  have same := sized_outside (memory.writeSized .W32 address word) .W32 (address + 4#64) digest _ outside
  simpa only [Memory.read8, same] using wordStore_byte memory address word i within

end Snappy.FrameCompress.ARM64
