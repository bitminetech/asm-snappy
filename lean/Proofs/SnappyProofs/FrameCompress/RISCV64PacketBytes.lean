import SnappyProofs.FrameCompress.RISCV64PacketGeometry

noncomputable section

set_option maxRecDepth 20000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.Compress.RISCV64
open EthLib.Base EthLib.Networking.Snappy
open Snappy.FrameCompress (preamble checksumBytes wrapChunk selectedChunk rawChunk encodedChunk)

def packetBytes (kind : CopyKind) (data payload : List UInt8) : List UInt8 :=
  wrapChunk (UInt8.ofBitVec (kind.tag.setWidth 8)) (checksumBytes data ++ payload)

theorem packetBytes_length (kind : CopyKind) (data bytes : List UInt8) :
    (packetBytes kind data bytes).length = 8 + bytes.length := by
  simp [packetBytes, wrapChunk]
  omega

private theorem packetTagSmall (kind : CopyKind) : kind.tag.toNat < 256 := by cases kind <;> decide

private theorem packed_clear (len : Addr) : ((len + 4#64) <<< 8) &&& 1#64 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
  by_cases bottom : i = 0
  · subst i
    simp
  · have bit : (1#64).getLsbD i = false := by
      have clear := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ i)))
      simp [BitVec.getLsbD_ofNat, clear]
    simp [bit]

private theorem packedHeader (kind : CopyKind) (len : Nat) (small : len ≤ 65536) :
    (packetHeaderValue kind len).toNat = (len + 4) * 256 + kind.tag.toNat := by
  have word : ((BitVec.ofNat 64 len + 4#64) <<< 8).toNat = (len + 4) * 256 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    change (((len % 2 ^ 64 + 4) % 2 ^ 64) * 256) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega : len < 2 ^ 64), Nat.mod_eq_of_lt (by omega : len + 4 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (len + 4) * 256 < 2 ^ 64)]
  cases kind with
  | compressed =>
    change (((BitVec.ofNat 64 len + 4#64) <<< 8) ||| 0#64).toNat = (len + 4) * 256 + 0
    rw [BitVec.or_zero, word]
    exact (Nat.add_zero _).symm
  | uncompressed =>
    change (((BitVec.ofNat 64 len + 4#64) <<< 8) ||| 1#64).toNat = (len + 4) * 256 + 1
    rw [← BitVec.add_eq_or_of_and_eq_zero _ _ (packed_clear (BitVec.ofNat 64 len)), BitVec.toNat_add, word]
    change ((len + 4) * 256 + 1) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)

private theorem packedList (kind : CopyKind) (length : Nat) :
    (ByteOrder.toLE 4 ((length + 4) * 256 + kind.tag.toNat)).toList =
      UInt8.ofBitVec (kind.tag.setWidth 8) :: (ByteOrder.toLE 3 (length + 4)).toList := by
  apply List.ext_getElem
  · simp
  · intro i left right
    cases i with
    | zero =>
      have modulo : ((length + 4) * 256 + kind.tag.toNat) % 256 = kind.tag.toNat % 256 := by omega
      simp only [ByteOrder.toLE_eq_div, List.getElem_cons_zero]
      apply congrArg UInt8.ofBitVec
      apply BitVec.eq_of_toNat_eq
      change (BitVec.ofNat 8 (((length + 4) * 256 + kind.tag.toNat) / 1)).toNat = (kind.tag.setWidth 8).toNat
      rw [Nat.div_one, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
      exact modulo
    | succ i =>
      have digit : (((length + 4) * 256 + kind.tag.toNat) / 256 ^ (i + 1)) =
          (length + 4) / 256 ^ i := by
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
        have tag := packetTagSmall kind
        have high : ((length + 4) * 256 + kind.tag.toNat) / 256 = length + 4 := by omega
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm (256 ^ i), ← Nat.div_div_eq_div_mul, high]
      simp [ByteOrder.toLE_eq_div, digit]

private theorem byteOrder4 (value : Addr) :
    (ByteOrder.toLE 4 value.toNat).toList =
      [UInt8.ofBitVec (wordByte value 0), UInt8.ofBitVec (wordByte value 1),
       UInt8.ofBitVec (wordByte value 2), UInt8.ofBitVec (wordByte value 3)] := by
  apply List.ext_getElem
  · simp
  · intro i left right
    have bound : i < 4 := by simpa using left
    have same : (BitVec.ofNat 8 (value.toNat / 256 ^ i)) = wordByte value i := by
      apply BitVec.eq_of_toNat_eq
      rw [wordByte, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, Nat.pow_mul]
    have leftByte : ((ByteOrder.toLE 4 value.toNat).toList)[i] = UInt8.ofNat (value.toNat / 256 ^ i) := by
      simp [ByteOrder.toLE_eq_div]
    refine leftByte.trans ?_
    have digit : UInt8.ofNat (value.toNat / 256 ^ i) = UInt8.ofBitVec (wordByte value i) := congrArg UInt8.ofBitVec same
    rw [digit]
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> rfl

theorem copyMem_append (memory : Memory) (target : Addr) (first last : List UInt8) :
    copyMem memory target (first ++ last) =
      copyMem (copyMem memory target first) (target + BitVec.ofNat 64 first.length) last := by
  induction first generalizing memory target with
  | nil => simp [copyMem]
  | cons b rest ih =>
    simp only [List.cons_append, copyMem, List.length_cons]
    rw [ih]
    have addr : target + 1#64 + BitVec.ofNat 64 rest.length = target + BitVec.ofNat 64 (rest.length + 1) := by
      rw [BitVec.add_assoc, BitVec.add_comm (1#64), BitVec.ofNat_add_ofNat]
    rw [addr]

private theorem packetWordMem_copy (memory : Memory) (target value : Addr) :
    packetWordMemory memory target value = copyMem memory target (ByteOrder.toLE 4 value.toNat).toList := by
  rw [byteOrder4]
  simp only [packetWordMemory, copyMem, BitVec.add_assoc]
  rfl

theorem packetMem_reference (memory : Memory) (kind : CopyKind) (target : Addr) (data payload : List UInt8)
    (fits : payload.length ≤ 65536) :
    packetMem memory kind target (Snappy.Crc32c.RISCV64.maskedOutput data.toByteArray) payload =
      copyMem memory target (packetBytes kind data payload) := by
  let crc := Snappy.Crc32c.RISCV64.maskedOutput data.toByteArray
  have checksum : (ByteOrder.toLE 4 crc.toNat).toList = checksumBytes data := by
    unfold crc Snappy.Crc32c.RISCV64.maskedOutput checksumBytes
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
      have h := (maskedCrc data.toByteArray).toBitVec.isLt
      omega)]
    have bytes : data.toByteArray = ⟨data.toArray⟩ := by
      exact congrArg ByteArray.mk (show data.toByteArray.data = data.toArray from List.data_toByteArray)
    rw [bytes, UInt32.toNat_toBitVec]
  rw [packetMem, packetHeaderMem, packetWordMem_copy, packetWordMem_copy, packedHeader kind _ fits,
    packedList, checksum]
  symm
  unfold packetBytes wrapChunk
  simp only [List.length_append, checksum_length, List.cons_append]
  rw [← List.cons_append, copyMem_append, copyMem_append]
  simp [Nat.add_comm 4 payload.length, BitVec.add_assoc]

theorem selected_packet {s : Invocation} {position width : Nat} (fits : position + width ≤ s.place.bytes.length)
    (encoded : ByteArray) :
    packetBytes (packetKind width encoded) (rawPayload s.place position width) (packetPayload s.place position width encoded) =
      selectedChunk (rawPayload s.place position width) (encodedPayload width encoded) := by
  unfold packetPayload packetKind selectedChunk chooseUncompressed
  rw [rawPayload_length fits]
  by_cases packed : (encodedPayload width encoded).length < width - width / 8
  · have refuse : ¬width - width / 8 ≤ (encodedPayload width encoded).length := by omega
    simp only [ite_eq_right refuse, ite_eq_left packed]
    rfl
  · have fallback : width - width / 8 ≤ (encodedPayload width encoded).length := by omega
    simp only [ite_eq_left fallback, ite_eq_right packed]
    rfl

end Snappy.FrameCompress.RISCV64
