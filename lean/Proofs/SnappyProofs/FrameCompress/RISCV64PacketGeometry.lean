import SnappyProofs.FrameCompress.RISCV64EncodePhase
import SnappyProofs.FrameCompress.RISCV64PacketChoice
import SnappyProofs.FrameCompress.RISCV64Emit

noncomputable section

set_option maxRecDepth 22000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event Region separatedPoint containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat containsSubregion)
open Snappy.FrameCompress (preamble preamble_size)

def rawPayload (p : Placement) (position width : Nat) : List UInt8 := (p.bytes.drop position).take width
def encodedPayload (width : Nat) (encoded : ByteArray) : List UInt8 := preamble width ++ encoded.toList

def packetKind (width : Nat) (encoded : ByteArray) : CopyKind :=
  if chooseUncompressed (encodedPayload width encoded).length width then .uncompressed else .compressed

def packetPayload (p : Placement) (position width : Nat) (encoded : ByteArray) : List UInt8 :=
  match packetKind width encoded with
  | .compressed => encodedPayload width encoded
  | .uncompressed => rawPayload p position width

def packetSource (p : Placement) (position : Nat) (kind : CopyKind) : Addr :=
  match kind with
  | .compressed => preambleAt p
  | .uncompressed => chunkAddress p position

theorem rawPayload_length {p : Placement} {position width : Nat} (fits : position + width ≤ p.bytes.length) :
    (rawPayload p position width).length = width := by
  simp only [rawPayload, List.length_take, List.length_drop]
  omega

theorem encodedPayload_length (width : Nat) (encoded : ByteArray) :
    (encodedPayload width encoded).length = (preamble width).length + encoded.size := by
  simp only [encodedPayload, List.length_append, EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]

theorem packetPayload_bound {p : Placement} {position width : Nat} (fits : position + width ≤ p.bytes.length)
    (encoded : ByteArray) : (packetPayload p position width encoded).length ≤ width := by
  unfold packetPayload packetKind
  by_cases raw : chooseUncompressed (encodedPayload width encoded).length width
  · simp only [ite_eq_left raw, rawPayload_length fits, Nat.le_refl]
  · simp only [ite_eq_right raw]
    unfold chooseUncompressed at raw
    omega

theorem outputPayloadIn {s : Invocation} (entry : Entry rawImage s) (space : ProducesOutput s.place) :
    s.place.output.contains s.place.outputPayload.base s.place.outputPayload.size := by
  have required := space.2
  have cap := entry.outputGeometric.2
  unfold requiredCapacity SnappyReference.frameBound at required
  have identifier : EthLib.Networking.Snappy.streamIdentifier.length = 10 := rfl
  exact containsOffset (entry.valid s.place.output (by simp)) (offset := 24)
    (by change 24 + (s.place.outputCapacity - 24) ≤ s.place.output.size; omega) (by change 0 < s.place.outputCapacity - 24; omega)

theorem packet_destination {s : Invocation} (entry : Entry rawImage s) (space : ProducesOutput s.place)
    {cursor count i : Nat} (minimum : 24 ≤ cursor) (room : cursor + 8 + count ≤ s.place.outputCapacity)
    (inside : i < 8 + count) :
    s.place.outputPayload.contains (s.place.output.base + BitVec.ofNat 64 cursor + BitVec.ofNat 64 i) 1 := by
  have normalized : s.place.output.base + BitVec.ofNat 64 cursor + BitVec.ofNat 64 i =
      s.place.outputPayload.base + BitVec.ofNat 64 (cursor + i - 24) := by
    change _ = s.place.output.base + 24#64 + BitVec.ofNat 64 (cursor + i - 24)
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
    rw [show 24 + (cursor + i - 24) = cursor + i by omega]
  rw [normalized]
  exact containsOffset (output_valid entry space) (by change cursor + i - 24 + 1 ≤ s.place.outputCapacity - 24; omega)
    (by decide)

theorem scratchOutputSeparate {s : Invocation} (entry : Entry rawImage s) :
    s.place.scratch.disjoint s.place.output := by
  have all := entry.separate
  change [s.place.wrapperPC, s.place.crcPC, s.place.rawPC rawImage, s.place.input, s.place.output,
    s.place.scratch, s.place.fullStack, s.place.crcTable].Pairwise Region.disjoint at all
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at all
  exact disjoint_symm (all.2.2.2.2.1 s.place.scratch (Or.inl rfl))

theorem inputOutputSeparate {s : Invocation} (entry : Entry rawImage s) :
    s.place.input.disjoint s.place.output := by
  have all := entry.separate
  change [s.place.wrapperPC, s.place.crcPC, s.place.rawPC rawImage, s.place.input, s.place.output,
    s.place.scratch, s.place.fullStack, s.place.crcTable].Pairwise Region.disjoint at all
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at all
  exact all.2.2.2.1 s.place.output (Or.inl rfl)

theorem inputPayloadIn {s : Invocation} (entry : Entry rawImage s) (positive : 0 < s.place.bytes.length) :
    s.place.input.contains s.place.payload.base s.place.payload.size := by
  have geometry := entry.inputGeometric
  exact containsOffset (entry.valid s.place.input (by simp)) (offset := s.place.offset)
    (by change s.place.offset + s.place.bytes.length ≤ s.place.input.size; omega)
    positive

theorem scratchDataIn {s : Invocation} (entry : Entry rawImage s) (space : ProducesOutput s.place) :
    s.place.scratch.contains (scratchData s.place).base (scratchData s.place).size := by
  have room := space.1
  have cap := entry.scratchGeometric.2
  exact containsOffset (entry.valid s.place.scratch (by simp)) (offset := 8) (width := 109264)
    (by omega) (by decide)

theorem packet_scratch_byte {s : Invocation} (entry : Entry rawImage s) (space : ProducesOutput s.place) {i : Nat}
    (bound : i < 65536) : (scratchData s.place).contains (preambleAt s.place + BitVec.ofNat 64 i) 1 := by
  have address : preambleAt s.place + BitVec.ofNat 64 i =
      (scratchData s.place).base + BitVec.ofNat 64 (32768 + i) := by
    change s.place.scratch.base + 32776#64 + BitVec.ofNat 64 i = s.place.scratch.base + 8#64 + BitVec.ofNat 64 (32768 + i)
    have offset : 8#64 + 32768#64 = 32776#64 := by decide +kernel
    rw [BitVec.ofNat_add, BitVec.add_assoc (s.place.scratch.base) (8#64),
      ← BitVec.add_assoc (8#64), offset, ← BitVec.add_assoc]
  rw [address]
  exact containsOffset (scratch_native entry space) (by omega : 32768 + i + 1 ≤ 109264) (by decide)

end Snappy.FrameCompress.RISCV64
