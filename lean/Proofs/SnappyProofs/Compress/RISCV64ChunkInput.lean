import SnappyProofs.Compress.RISCV64CalleeGeometry

noncomputable section

namespace Snappy.Compress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (containsSubregion)

theorem chunkInput {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    {processed written : Nat} (remaining : processed < start.place.bytes.length)
    {i : Nat} {byte : UInt8} (selected : (encoderCall start cur processed written).input[i]? = some byte) :
    cur.memory.read8 (chunkPointer start.place processed + BitVec.ofNat 64 i) = byte.toBitVec := by
  have inside := (List.getElem?_eq_some_iff.mp selected).choose
  change i < ((start.place.bytes.drop processed).take (chunkSize start.place processed)).length at inside
  rw [chunkLength] at inside
  have index : processed + i < start.place.bytes.length := by
    have width := Nat.min_le_left (start.place.bytes.length - processed) 65536
    unfold chunkSize at inside
    omega
  change ((start.place.bytes.drop processed).take (chunkSize start.place processed))[i]? = some byte at selected
  rw [List.getElem?_take_of_lt inside, List.getElem?_drop] at selected
  unfold chunkPointer
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have validInput := entry.valid start.place.input (by simp)
  have envelope := inputPayloadWithin entry (by omega : 0 < start.place.bytes.length)
  have valid := containedRegionValid envelope validInput
  have region := containsOffset valid (by change processed + i + 1 ≤ start.place.bytes.length; omega) (by decide)
  have inInput := containsSubregion envelope region
  unfold Arm64.Memory.read8
  rw [cur.cells _ (fun conflict => (entry.fixed _ conflict).1 inInput)]
  exact entry.payload _ _ selected

end Snappy.Compress.RISCV64
