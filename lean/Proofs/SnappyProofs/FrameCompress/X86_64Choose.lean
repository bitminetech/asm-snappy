import SnappyProofs.FrameCompress.X86_64Select
import SnappyProofs.FrameCompress.X86_64EncodePhase
import SnappyProofs.FrameCompress.X86_64PacketPhase

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.FrameCompress (selectedChunk preamble)
open Snappy.CompressBlock.X86_64 (spanBytes)
open Snappy.ReadLength.X86_64 (Access)

def chooseKind (size encoded : Nat) : CopyKind :=
  if encoded < size - size / 8 then .compressed else .uncompressed

def choosePayload (kind : CopyKind) (source encoded : List UInt8) : List UInt8 :=
  match kind with
  | .compressed => encoded
  | .uncompressed => source

structure ChoiceInput (base : Val) (s : Cpu) (data : ByteArray) (encoded : List UInt8) : Prop where
  pc : s.rip = base + 237#64
  live : s.ms = none
  image : ImageLoaded base s.mem
  takeTarget : canonical (base + 344#64) = true
  count : (chunkCount s).toNat = data.toList.length
  encodedLength : (encodedCount s).toNat = encoded.length
  maximum : data.toList.length ≤ 65536
  mask : Value.trunc .d (s.mem.readSize .d (s.regs.rsp + 16#64)) = checksumWord data
  rawBytes : spanBytes s.mem (s.regs.rbx + s.regs.r15) data.toList.length = data.toList
  compressedBytes : spanBytes s.mem (payloadBase s) encoded.length = encoded

private theorem threshold_nat (s : Cpu) :
    (compressionThreshold s).toNat = (chunkCount s).toNat - (chunkCount s).toNat / 8 := by
  let n := chunkCount s
  have shifted : (n >>> 3).toNat = n.toNat / 8 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have atMost : n >>> 3 ≤ n := by
    change (n >>> 3).toNat ≤ n.toNat
    rw [shifted]
    exact Nat.div_le_self ..
  change (n - (n >>> 3)).toNat = _
  rw [BitVec.toNat_sub_of_le atMost, shifted]

theorem ChoiceInput.useRaw {base : Val} {s : Cpu} {data : ByteArray} {encoded : List UInt8}
    (input : ChoiceInput base s data encoded) :
    takeRaw s ↔ ¬encoded.length < data.toList.length - data.toList.length / 8 := by
  unfold takeRaw
  rw [threshold_nat, input.count, input.encodedLength]
  omega

structure Chosen (base : Val) (s t : Cpu) (data : ByteArray) (encoded : List UInt8) : Prop where
  replay : Selected base s t
  pc : t.rip = base + (match chooseKind data.toList.length encoded.length with
    | .compressed => 276#64 | .uncompressed => 344#64)
  keptCount : (payloadCount t (chooseKind data.toList.length encoded.length)).toNat =
    (choosePayload (chooseKind data.toList.length encoded.length) data.toList encoded).length
  payload : spanBytes t.mem (payloadSource t (chooseKind data.toList.length encoded.length))
    (choosePayload (chooseKind data.toList.length encoded.length) data.toList encoded).length =
    choosePayload (chooseKind data.toList.length encoded.length) data.toList encoded
  mask : t.regs.rdx = checksumWord data

theorem replay_choice {base : Val} {s : Cpu} {data : ByteArray} {encoded : List UInt8}
    (input : ChoiceInput base s data encoded) :
    ∃ finish, LocalPath base s finish (selectTrace base s.regs.rsp) ∧ Chosen base s finish data encoded := by
  obtain ⟨finish, path, result⟩ := replay_select input.image input.pc input.live input.takeTarget
  have stack : finish.regs.rsp = s.regs.rsp :=
    result.kept .rsp (by decide) (by decide) (by decide) (by decide)
  have bx : finish.regs.rbx = s.regs.rbx :=
    result.kept .rbx (by decide) (by decide) (by decide) (by decide)
  have position : finish.regs.r15 = s.regs.r15 :=
    result.kept .r15 (by decide) (by decide) (by decide) (by decide)
  have crc : finish.regs.rdx = checksumWord data := result.checksum.trans input.mask
  refine ⟨finish, path, ⟨result, ?_, ?_, ?_, crc⟩⟩
  · rw [chooseKind, result.pc]
    by_cases choice : encoded.length < data.toList.length - data.toList.length / 8
    · have out : ¬takeRaw s := fun raw => (input.useRaw.mp raw) choice
      simp [choice, out]
    · have out : takeRaw s := input.useRaw.mpr choice
      simp [choice, out]
  · unfold chooseKind
    split
    · exact congrArg BitVec.toNat result.length |>.trans input.encodedLength
    · unfold payloadCount choosePayload
      rw [result.memory, stack]
      exact input.count
  · unfold chooseKind
    split
    · unfold choosePayload payloadSource
      rw [result.scratch, result.memory]
      exact input.compressedBytes
    · unfold choosePayload payloadSource
      rw [bx, position, result.memory]
      exact input.rawBytes

theorem chosen_reference (source encoded : List UInt8) :
    packetBytes (chooseKind source.length encoded.length) source
      (choosePayload (chooseKind source.length encoded.length) source encoded) =
      selectedChunk source encoded := by
  unfold chooseKind selectedChunk
  split <;>
    simp [packetBytes, choosePayload, headerBytes, CopyKind.tag, Snappy.FrameCompress.encodedChunk,
      Snappy.FrameCompress.rawChunk, Snappy.FrameCompress.wrapChunk, List.append_assoc, Nat.add_comm]

end Snappy.FrameCompress.X86_64
