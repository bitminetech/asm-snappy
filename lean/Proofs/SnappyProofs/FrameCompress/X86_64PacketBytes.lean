import SnappyProofs.FrameCompress.X86_64PacketHeader
import SnappyProofs.FrameCompress.X86_64ChecksumPhase
import SnappyProofs.FrameCompress.EthLibEncoding
import SnappyProofs.UncompressBlock.X86_64Memory

namespace Snappy.FrameCompress.X86_64

open X86
open EthLib.Base EthLib.Networking.Snappy
open Snappy.CompressBlock.X86_64 (ContainsByte WriteSpan spanBytes preserve_read_outside_writeN)

def CopyKind.tag : CopyKind → UInt8
  | .compressed => compressedType
  | .uncompressed => uncompressedType

def headerBytes (kind : CopyKind) (count : Nat) : List UInt8 :=
  kind.tag :: (ByteOrder.toLE 3 (count + 4)).toList

@[simp] theorem headerBytes_length (kind : CopyKind) (count : Nat) : (headerBytes kind count).length = 4 := by
  simp [headerBytes]

theorem lowDword (value : Val) : (Value.trunc .d value).toNat = value.toNat % 2 ^ 32 := by
  rw [Value.trunc, BitVec.toNat_and, show Size.d.mask.toNat = 2 ^ 32 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem headPack (length : Val) (small : length.toNat + 4 < 2 ^ 24) :
    ((length + 4#64) <<< 8).toNat = (length.toNat + 4) * 256 := by
  have lengthFits : length.toNat + 4 < 2 ^ 64 := by omega
  have wordFits : (length.toNat + 4) * 256 < 2 ^ 64 := by omega
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]
  change (((length.toNat + 4) % 2 ^ 64) * 256) % 2 ^ 64 = _
  rw [Nat.mod_eq_of_lt lengthFits, Nat.mod_eq_of_lt wordFits]

private theorem packedClear (length : Val) :
    (Value.trunc .d ((length + 4#64) <<< 8)) &&& 1#64 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Value.trunc, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
  by_cases bottom : i = 0
  · subst i
    simp
  · have bit : (1#64).getLsbD i = false := by
      have clear := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ i)))
      simp [BitVec.getLsbD_ofNat, clear]
    simp [bit]

theorem headerWord_nat (s : Cpu) (kind : CopyKind)
    (small : (payloadCount s kind).toNat + 4 < 2 ^ 24) :
    (Value.trunc .d (headerWord s kind)).toNat =
      ((payloadCount s kind).toNat + 4) * 256 + kind.tag.toNat := by
  cases kind with
  | compressed =>
    change (Value.trunc .d (Value.trunc .d ((payloadCount s .compressed + 4#64) <<< 8))).toNat = _
    rw [lowDword, lowDword, headPack _ small, Nat.mod_mod]
    change ((payloadCount s .compressed).toNat + 4) * 256 % 2 ^ 32 =
      ((payloadCount s .compressed).toNat + 4) * 256 + 0
    rw [Nat.mod_eq_of_lt (by omega : ((payloadCount s .compressed).toNat + 4) * 256 < 2 ^ 32)]
    omega
  | uncompressed =>
    let length := payloadCount s .uncompressed
    have lengthFits : length.toNat + 4 < 2 ^ 24 := small
    let shifted := Value.trunc .d ((length + 4#64) <<< 8)
    have zero := packedClear length
    have combine : shifted ||| 1#64 = shifted + 1#64 :=
      (BitVec.add_eq_or_of_and_eq_zero shifted 1#64 zero).symm
    have numeric : shifted.toNat = (length.toNat + 4) * 256 := by
      unfold shifted
      rw [lowDword, headPack _ small, Nat.mod_eq_of_lt (by omega)]
    change (Value.trunc .d (Value.trunc .d (shifted ||| 1#64))).toNat = _
    rw [lowDword, lowDword, Nat.mod_mod, combine, BitVec.toNat_add, numeric]
    change ((((length.toNat + 4) * 256 + 1) % 2 ^ 64) % 2 ^ 32) = (length.toNat + 4) * 256 + 1
    rw [Nat.mod_eq_of_lt (by omega : (length.toNat + 4) * 256 + 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (length.toNat + 4) * 256 + 1 < 2 ^ 32)]

theorem storeDword_span (m : Mem) (address value : Val) :
    WriteSpan m (m.writeSize .d address value) address (ByteOrder.toLE 4 value.toNat).toList := by
  have size : (ByteOrder.toLE 4 value.toNat).toList.length = 4 := by simp
  refine ⟨?_, ?_⟩
  · apply List.ext_getElem
    · simp [spanBytes, size]
    · intro i left right
      have lane : i < 4 := by omega
      simp only [spanBytes, List.getElem_ofFn]
      change UInt8.ofBitVec ((m.writeN address value 4).read (address + BitVec.ofNat 64 i)) = _
      rw [Snappy.UncompressBlock.X86_64.read_writeN_inside m address value 4 i lane (by decide)]
      have digit : ((BitVec.ofNat 8 (value.toNat / 256 ^ i))) = (value >>> (8 * i)).setWidth 8 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
          Nat.shiftRight_eq_div_pow, Nat.pow_mul]
      have rightByte : ((ByteOrder.toLE 4 value.toNat).toList)[i] =
          UInt8.ofNat (value.toNat / 256 ^ i) := by simp [ByteOrder.toLE_eq_div]
      exact (congrArg UInt8.ofBitVec digit).symm.trans rightByte.symm
  · intro point outside
    rw [size] at outside
    exact preserve_read_outside_writeN _ _ _ _ _ outside

private theorem packedHeaderList (kind : CopyKind) (length : Nat) :
    (ByteOrder.toLE 4 ((length + 4) * 256 + kind.tag.toNat)).toList = headerBytes kind length := by
  apply List.ext_getElem
  · simp
  · intro i left right
    cases i with
    | zero =>
      have tag : kind.tag.toNat < 256 := kind.tag.toBitVec.isLt
      simp [ByteOrder.toLE_eq_div, headerBytes]
    | succ i =>
      have digit : (((length + 4) * 256 + kind.tag.toNat) / 256 ^ (i + 1)) =
          (length + 4) / 256 ^ i := by
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
        have tag : kind.tag.toNat < 256 := kind.tag.toBitVec.isLt
        have high : ((length + 4) * 256 + kind.tag.toNat) / 256 = length + 4 := by omega
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm (256 ^ i), ← Nat.div_div_eq_div_mul, high]
      simp [ByteOrder.toLE_eq_div, headerBytes, digit]

theorem header_written {base : Val} {s t : Cpu} {kind : CopyKind}
    (header : HeaderResult base kind s t)
    (small : (payloadCount s kind).toNat + 4 < 2 ^ 24)
    (crc : s.regs.rdx = checksumWord data) :
    WriteSpan s.mem t.mem s.regs.rbp
      (headerBytes kind (payloadCount s kind).toNat ++ Snappy.FrameCompress.checksumBytes data.toList) := by
  rw [header.memory, headerMem]
  have firstWord := storeDword_span s.mem s.regs.rbp (Value.trunc .d (headerWord s kind))
  rw [headerWord_nat s kind small, packedHeaderList] at firstWord
  have rest := storeDword_span (s.mem.writeSize .d s.regs.rbp (Value.trunc .d (headerWord s kind)))
    (s.regs.rbp + 4#64) (Value.trunc .d s.regs.rdx)
  have digest : (Value.trunc .d s.regs.rdx).toNat = (maskedCrc data).toNat := by
    rw [crc, lowDword, checksumWord]
    have limit := (maskedCrc data).toBitVec.isLt
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rfl
  rw [digest] at rest
  have body : (⟨data.toList.toArray⟩ : ByteArray) = data := by
    rw [EthLib.Base.toList_eq_data_toList]
  have digestBytes : (ByteOrder.toLE 4 (maskedCrc data).toNat).toList =
      Snappy.FrameCompress.checksumBytes data.toList := by
    rw [Snappy.FrameCompress.checksumBytes, body]
  rw [digestBytes] at rest
  have written := firstWord.append (b := Snappy.FrameCompress.checksumBytes data.toList)
    (by rw [headerBytes_length]; exact rest) (by simp)
  exact written

end Snappy.FrameCompress.X86_64
