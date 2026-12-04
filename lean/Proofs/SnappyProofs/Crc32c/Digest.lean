import SnappyProofs.Crc32c.Table
import EthLib.Networking.Snappy.Frame

namespace SnappyProofs.Crc32c

open EthLib.Cryptography.Hash

set_option maxHeartbeats 2000000 in
private theorem reverse_byte (byte : UInt8) :
    (Crc.reverseBits byte).toBitVec = byte.toBitVec.reverse := by
  have finite : ∀ value : Fin 256,
      (Crc.reverseBits (UInt8.ofNat value.val)).toBitVec =
        (UInt8.ofNat value.val).toBitVec.reverse := by
    decide +kernel
  simpa only [Fin.val_mk, UInt8.ofNat_toNat] using finite ⟨byte.toNat, byte.toBitVec.isLt⟩

private theorem reverse_pack (word : Word) :
    let byte (shift : Nat) := (((word >>> shift).setWidth 8).reverse).setWidth 32
    byte 24 ||| (byte 16 <<< 8) ||| (byte 8 <<< 16) ||| (byte 0 <<< 24) = word.reverse := by
  intro byte
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i within
  unfold byte
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_reverse,
    BitVec.getMsbD_eq_getLsbD, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    decide_eq_true within, Bool.true_and]
  by_cases first : i < 8
  · simp [first, show i < 16 by omega, show i < 24 by omega,
      show 24 + (8 - 1 - i) = 32 - 1 - i by omega, show 7 - i < 8 by omega]
  · by_cases second : i < 16
    · simp [first, second, show i < 24 by omega, show i - 8 < 8 by omega,
        show 16 + (8 - 1 - (i - 8)) = 32 - 1 - i by omega,
        show i - 8 < 32 by omega, show 7 - (i - 8) < 8 by omega]
    · by_cases third : i < 24
      · simp [first, second, third, show i - 16 < 8 by omega, show ¬i - 8 < 8 by omega,
          show 8 + (8 - 1 - (i - 16)) = 32 - 1 - i by omega,
          show i - 16 < 32 by omega, show 7 - (i - 16) < 8 by omega]
      · simp [first, second, third, show i - 24 < 8 by omega,
          show ¬i - 8 < 8 by omega, show ¬i - 16 < 8 by omega,
          show (8 - 1 - (i - 24)) = 32 - 1 - i by omega,
          show i - 24 < 32 by omega, show 31 - i < 8 by omega]

private theorem reverse_not (word : Word) : (~~~word).reverse = ~~~word.reverse := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i within
  have opposite : 32 - 1 - i < 32 := by omega
  rw [BitVec.getLsbD_not, BitVec.getLsbD_reverse, BitVec.getLsbD_reverse]
  simp only [BitVec.getMsbD_eq_getLsbD, decide_eq_true within, Bool.true_and,
    BitVec.getLsbD_not, decide_eq_true opposite]

private theorem reverse_packed_uint (word : UInt32) :
    (EthLib.Base.uint32OfBytes (Crc.reverseBits (word >>> 24).toUInt8)
      (Crc.reverseBits (word >>> 16).toUInt8) (Crc.reverseBits (word >>> 8).toUInt8)
      (Crc.reverseBits word.toUInt8)).toBitVec = word.toBitVec.reverse := by
  change ((Crc.reverseBits (word >>> 24).toUInt8).toBitVec.setWidth 32 |||
    ((Crc.reverseBits (word >>> 16).toUInt8).toBitVec.setWidth 32 <<< 8) |||
    ((Crc.reverseBits (word >>> 8).toUInt8).toBitVec.setWidth 32 <<< 16) |||
    ((Crc.reverseBits word.toUInt8).toBitVec.setWidth 32 <<< 24)) = word.toBitVec.reverse
  simp only [reverse_byte]
  exact reverse_pack word.toBitVec

theorem crc32c_word (input : ByteArray) :
    (Crc32c.crc32c input).toBitVec =
      ~~~(input.data.toList.foldl linkedTableStep 0xffffffff#32) := by
  rw [linked_table_remainder, ← reverse_not]
  exact reverse_packed_uint (~~~Crc.remainder Crc32c.generator input)

def maskWord (remainder : Word) : Word :=
  let crc := ~~~remainder
  ((crc >>> 15) ||| (crc <<< 17)) + 0xa282ead8#32

theorem linked_table_maskedCrc (input : ByteArray) :
    maskWord (input.data.toList.foldl linkedTableStep 0xffffffff#32) =
      (EthLib.Networking.Snappy.maskedCrc input).toBitVec := by
  unfold maskWord EthLib.Networking.Snappy.maskedCrc
  rw [← crc32c_word]
  rfl


end SnappyProofs.Crc32c
