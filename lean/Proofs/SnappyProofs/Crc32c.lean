import EthLib.Networking.Snappy.Frame
import Std.Tactic.BVDecide

namespace SnappyProofs.Crc32c

open EthLib.Cryptography.Hash

def reflectedBit (acc : UInt32) : UInt32 :=
  (acc >>> 1) ^^^ (if acc &&& 1 == 1 then 0x82f63b78 else 0)

def reflectedByte (acc : UInt32) : UInt32 :=
  reflectedBit (reflectedBit (reflectedBit (reflectedBit
    (reflectedBit (reflectedBit (reflectedBit (reflectedBit acc)))))))

def tableEntry (index : UInt8) : UInt32 := reflectedByte index.toUInt32

def tableUpdate (acc : UInt32) (byte : UInt8) : UInt32 :=
  (acc >>> 8) ^^^ tableEntry (byte ^^^ acc.toUInt8)

private def reflect (acc : UInt32) : UInt32 := UInt32.ofBitVec acc.toBitVec.reverse

private def bitIndices : List UInt8 := [0, 1, 2, 3, 4, 5, 6, 7]

private theorem shiftByte_bits (acc : UInt32) (byte : UInt8) :
    Crc.shiftByte Crc32c.generator acc byte =
      bitIndices.foldl (fun state i => Crc.shift Crc32c.generator state ((byte >>> i) &&& 1 == 1)) acc := rfl

private theorem reverseBits_steps (byte : UInt8) :
    Crc.reverseBits byte =
      bitIndices.foldl (fun acc i => acc ||| (((byte >>> i) &&& 1) <<< (7 - i))) 0 := rfl

private theorem tableUpdate_eq_reflectedByte (acc : UInt32) (byte : UInt8) :
    tableUpdate acc byte = reflectedByte (acc ^^^ byte.toUInt32) := by
  unfold tableUpdate tableEntry reflectedByte reflectedBit
  bv_decide

private theorem reflect_shiftByte (acc : UInt32) (byte : UInt8) :
    reflect (Crc.shiftByte Crc32c.generator acc byte) = tableUpdate (reflect acc) byte := by
  rw [tableUpdate_eq_reflectedByte, shiftByte_bits]
  simp only [bitIndices, List.foldl_cons, List.foldl_nil,
    Crc.shift, Crc32c.generator, reflect, reflectedByte, reflectedBit]
  bv_decide

private theorem reflect_foldl (bytes : List UInt8) (acc : UInt32) :
    reflect (bytes.foldl (Crc.shiftByte Crc32c.generator) acc) =
      bytes.foldl tableUpdate (reflect acc) := by
  induction bytes generalizing acc with
  | nil => rfl
  | cons byte rest ih => simp only [List.foldl_cons, ih, reflect_shiftByte]

private theorem digest_eq_reflect (crc : UInt32) :
    EthLib.Base.uint32OfBytes (Crc.reverseBits (crc >>> 24).toUInt8)
      (Crc.reverseBits (crc >>> 16).toUInt8) (Crc.reverseBits (crc >>> 8).toUInt8)
      (Crc.reverseBits crc.toUInt8) = reflect crc := by
  simp only [reverseBits_steps, bitIndices, List.foldl_cons, List.foldl_nil,
    EthLib.Base.uint32OfBytes, reflect]
  bv_decide

private theorem reflect_not (crc : UInt32) : reflect (~~~crc) = ~~~(reflect crc) := by
  unfold reflect
  bv_decide

private theorem reference_crc (input : ByteArray) :
    Crc32c.crc32c input = reflect (~~~(Crc.remainder Crc32c.generator input)) :=
  digest_eq_reflect _

def maskedTableCrc (input : ByteArray) : UInt32 :=
  let crc := ~~~(input.data.toList.foldl tableUpdate 0xffffffff)
  ((crc >>> 15) ||| (crc <<< 17)) + 0xa282ead8

/-- The reflected table recurrence used by the assembly computes EthLib's masked CRC. -/
theorem maskedTableCrc_eq_ethlib (input : ByteArray) :
    maskedTableCrc input = EthLib.Networking.Snappy.maskedCrc input := by
  have init : reflect 0xffffffff = 0xffffffff := by decide +kernel
  unfold maskedTableCrc EthLib.Networking.Snappy.maskedCrc
  rw [reference_crc, reflect_not, Crc.remainder, reflect_foldl, init]

end SnappyProofs.Crc32c
