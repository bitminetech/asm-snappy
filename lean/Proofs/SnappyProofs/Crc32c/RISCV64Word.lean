import SnappyProofs.Crc32c.Digest

namespace Snappy.Crc32c.RISCV64

open SnappyProofs.Crc32c (linkedTableStep maskWord)

abbrev DWord := BitVec 64
abbrev Word := BitVec 32

def byteIndex (word : Word) (byte : UInt8) : BitVec 8 :=
  (word ^^^ byte.toBitVec.setWidth 32).setWidth 8

theorem bitMask (word : DWord) :
    word &&& 255#64 = (word.setWidth 8).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i within
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, decide_eq_true within, Bool.true_and]
  have mask : (255#64).getLsbD i = decide (i < 8) := by
    rw [show 255#64 = (BitVec.allOnes 8).setWidth 64 by decide, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_allOnes, decide_eq_true within, Bool.true_and]
  rw [mask, Bool.and_comm]

theorem padded_index (word : DWord) (byte : UInt8) :
    ((byte.toBitVec.setWidth 64 ^^^ word) &&& 255#64) =
      (byteIndex (word.setWidth 32) byte).setWidth 64 := by
  rw [bitMask]
  unfold byteIndex
  congr 1
  rw [BitVec.setWidth_xor, BitVec.setWidth_xor, BitVec.xor_comm]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64),
    BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32), BitVec.setWidth_eq]

theorem table_address (base : DWord) (offset : Nat) (index : BitVec 8) :
    base + BitVec.ofNat 64 offset + (index.setWidth 64 <<< 2) =
      base + BitVec.ofNat 64 (offset + 4 * index.toNat) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64), BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mul_comm]

theorem crc_update (word : Word) (byte : UInt8) :
    (word.setWidth 64 >>> 8) ^^^
      (SnappyModels.Crc32c.tableWords[(byteIndex word byte).toNat]!).toBitVec.setWidth 64 =
      (linkedTableStep word byte).setWidth 64 := by
  let item := (SnappyModels.Crc32c.tableWords[(byteIndex word byte).toNat]!).toBitVec
  change (word.setWidth 64 >>> 8) ^^^ item.setWidth 64 = ((word >>> 8) ^^^ item).setWidth 64
  rw [BitVec.setWidth_xor, BitVec.setWidth_ushiftRight (by decide : 32 ≤ 64)]

private theorem low_word (value : DWord) :
    (value <<< 32) >>> 32 = (value.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i within
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_setWidth]
  have neg : ¬32 + i < 32 := by omega
  rw [show 32 + i - 32 = i by omega]
  simp only [decide_eq_true within, Bool.true_and, decide_eq_false neg, Bool.not_false]
  simp only [show 32 + i < 64 ↔ i < 32 by omega, Bool.and_true]

private theorem complement_wide (word : Word) :
    word.setWidth 64 ^^^ 0xffffffff#64 = (~~~word).setWidth 64 := by
  have bits : 0xffffffff#64 = (BitVec.allOnes 32).setWidth 64 := by decide
  rw [bits, ← BitVec.setWidth_xor, BitVec.xor_allOnes]

theorem suffix_word (word : Word) :
    let crc := word.setWidth 64 ^^^ 0xffffffff#64
    let rotate := (crc >>> 15) ||| (crc <<< 17)
    ((rotate + 0xa282ead8#64) <<< 32) >>> 32 = (maskWord word).setWidth 64 := by
  dsimp only
  rw [complement_wide, low_word]
  let crc := ~~~word
  change ((((crc.setWidth 64 >>> 15) ||| (crc.setWidth 64 <<< 17)) + 0xa282ead8#64).setWidth 32).setWidth 64 =
    (((crc >>> 15) ||| (crc <<< 17)) + 0xa282ead8#32).setWidth 64
  rw [BitVec.setWidth_add, BitVec.setWidth_or, BitVec.setWidth_shiftLeft_of_le (by decide : 32 ≤ 64),
    ← BitVec.setWidth_ushiftRight (by decide : 32 ≤ 64)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  rfl
  all_goals decide

end Snappy.Crc32c.RISCV64
