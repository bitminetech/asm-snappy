import SnappyProofs.FrameCompress.ARM64EncodedEffects

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.GetUncompressedLength.ARM64 (disjointOffsets)
open Snappy.CompressBlock.ARM64 (callOutput CallResult spanBytes)

def encodedOffset (place : Placement) (i : Nat) : Addr :=
  place.scratch.base + BitVec.ofNat 64 (blockOffset + i)

private theorem insideScratchDistinct {s : Invocation} (entry : Entry s) {i j : Nat}
    (first : i < s.place.scratch.size) (second : j < s.place.scratch.size) (different : i ≠ j) :
    s.place.scratch.base + BitVec.ofNat 64 i ≠ s.place.scratch.base + BitVec.ofNat 64 j := by
  intro same
  have width := entry.mapped s.place.scratch (by simp)
  unfold SupportedExtent at width
  have numbers := congrArg BitVec.toNat ((BitVec.add_right_inj s.place.scratch.base).mp same)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at numbers
  exact different numbers

theorem encoded_preamble_byte {s : Invocation} {before ready finish : State} {position width : Nat}
    {bytes : ByteArray} {count : Nat} {trace : List Snappy.CompressBlock.ARM64.Access}
    (entry : Entry s) (prepared : PreparedEncoder s before ready position width)
    (result : CallResult (blockBase s.place.code) ready finish bytes count trace)
    (i : Nat) (within : i < (Snappy.FrameCompress.preamble width).length) :
    finish.mem.read8 (encodedOffset s.place i) = ((Snappy.FrameCompress.preamble width)[i]'within).toBitVec ∧
      finish.mem.canRead (encodedOffset s.place i) 1 = true := by
  let header := Snappy.FrameCompress.preamble width
  have small := prepared.grants.preLength
  have cap := prepared.grants.capacity
  have fits := entry.scratchFits
  have bytesBound := block_result_bound entry prepared.grants result
  have required := scratch_fits prepared.grants.maximum
  have range : blockOffset + i < s.place.scratch.size := by omega
  let address := encodedOffset s.place i
  have awayCursor : Snappy.CompressBlock.ARM64.Away (ready.readReg64 .x2) 8 address := by
    intro j bound
    rw [prepared.grants.cursor, prepared.grants.current, BitVec.add_assoc]
    change encodedOffset s.place i ≠ stackFloor s.cpu + (BitVec.ofNat 64 120 + BitVec.ofNat 64 j)
    rw [← BitVec.ofNat_add]
    exact Ne.symm (disjointOffsets (entry.region_valid (frameRegion s) (by simp))
      (entry.region_valid s.place.scratch (by simp)) (entry.stackSeparate s.place.scratch (by simp))
      (i := 120 + j) (j := blockOffset + i) (by change 120 + j < 128; omega) range)
  have keep : finish.mem.cells address = ready.mem.cells address := by
    refine result.effects address ?_ ?_ awayCursor
    · intro j lane
      rw [prepared.grants.initialOut, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact insideScratchDistinct entry range (by omega) (by omega)
    · intro j lane
      rw [prepared.grants.table, BitVec.add_assoc]
      change encodedOffset s.place i ≠ s.place.scratch.base + (BitVec.ofNat 64 8 + BitVec.ofNat 64 j)
      rw [← BitVec.ofNat_add]
      exact insideScratchDistinct entry range (by
        change 109272 ≤ s.place.scratchCapacity at cap
        omega) (by change 32776 + i ≠ 8 + j; omega)
  have write := writePreambleBytes_at before.mem (s.place.scratch.base + BitVec.ofNat 64 blockOffset)
    header i (by change header.length < 2 ^ 64; exact Nat.lt_of_le_of_lt small (by decide)) within
  have addr : s.place.scratch.base + BitVec.ofNat 64 blockOffset + BitVec.ofNat 64 i = address := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  rw [addr] at write
  have wasSet : ready.mem.cells address =
      (writePreambleBytes before.mem (s.place.scratch.base + BitVec.ofNat 64 blockOffset) header).cells address := by
    rw [prepared.memory]
    apply write64_cells_outside
    intro j bound
    have different := awayCursor j bound
    rw [prepared.grants.cursor] at different
    simpa only [blockCursorSlot, prepared.sameFrame] using different
  refine ⟨?_, ?_⟩
  · change finish.mem.read8 address = header[i].toBitVec
    rw [Memory.read8, keep, wasSet]
    exact write.1
  · have init : finish.mem.isLazyFree address = false := by
      simpa only [Memory.isLazyFree, keep, wasSet] using write.2
    have perm : finish.mem.allPerm (·.r) address 1 = true := by
      rw [allPerm_eq result.runs.permissions, allPerm_eq prepared.grants.immutable.permissions]
      exact allPerm_slice entry.scratchRead (blockOffset + i) 1 (by omega)
    change finish.mem.canRead address 1 = true
    rw [Memory.canRead, perm]
    simp [Memory.allNoLazyFree, init]

theorem encoded_payload_byte {s : Invocation} {before ready finish : State} {position width : Nat}
    {bytes : ByteArray} {count : Nat} {trace : List Snappy.CompressBlock.ARM64.Access}
    (entry : Entry s) (images : CalleeImages s.place s.cpu.mem)
    (prepared : PreparedEncoder s before ready position width)
    (result : CallResult (blockBase s.place.code) ready finish bytes count trace)
    (i : Nat) (within : i < bytes.size) :
    finish.mem.read8 (encodedOffset s.place ((Snappy.FrameCompress.preamble width).length + i)) =
      bytes.data[i].toBitVec ∧
      finish.mem.canRead (encodedOffset s.place ((Snappy.FrameCompress.preamble width).length + i)) 1 = true := by
  have addr : callOutput ready + BitVec.ofNat 64 i =
      encodedOffset s.place ((Snappy.FrameCompress.preamble width).length + i) := by
    rw [prepared.grants.initialOut, BitVec.add_assoc, ← BitVec.ofNat_add, encodedOffset, Nat.add_assoc]
  have readable := encoder_bytes_readable entry images prepared.grants result i 1 (by omega)
  rw [addr] at readable
  have byte := congrArg (fun xs : List UInt8 => xs[i]?) result.output
  have correct : UInt8.ofBitVec (finish.mem.read8 (callOutput ready + BitVec.ofNat 64 i)) =
      bytes.data[i] := by
    have left : i < (spanBytes finish.mem (callOutput ready) bytes.size).length := by
      simpa [spanBytes] using within
    rw [List.getElem?_eq_getElem left, EthLib.Base.toList_eq_data_toList,
      List.getElem?_eq_getElem (by simpa using within), Array.getElem_toList] at byte
    exact Option.some.inj (by simpa [spanBytes] using byte)
  rw [addr] at correct
  exact ⟨by simpa using congrArg UInt8.toBitVec correct, readable⟩

theorem encoded_bytes_view {s : Invocation} {before ready finish : State} {position width : Nat}
    {bytes : ByteArray} {count : Nat} {trace : List Snappy.CompressBlock.ARM64.Access}
    (entry : Entry s) (images : CalleeImages s.place s.cpu.mem)
    (prepared : PreparedEncoder s before ready position width)
    (result : CallResult (blockBase s.place.code) ready finish bytes count trace)
    (i : Nat) (within : i < (Snappy.FrameCompress.preamble width ++ bytes.toList).length) :
    finish.mem.read8 (encodedOffset s.place i) =
      ((Snappy.FrameCompress.preamble width ++ bytes.toList)[i]'within).toBitVec ∧
      finish.mem.canRead (encodedOffset s.place i) 1 = true := by
  by_cases first : i < (Snappy.FrameCompress.preamble width).length
  · rw [List.getElem_append_left first]
    exact encoded_preamble_byte entry prepared result i first
  · let index := i - (Snappy.FrameCompress.preamble width).length
    have more : index < bytes.size := by
      simp only [List.length_append, EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data] at within
      dsimp [index]
      omega
    have span := encoded_payload_byte entry images prepared result index more
    have indexEq : (Snappy.FrameCompress.preamble width).length + index = i := by dsimp [index]; omega
    rw [indexEq] at span
    rw [List.getElem_append_right (Nat.le_of_not_gt first)]
    simp only [EthLib.Base.toList_eq_data_toList, Array.getElem_toList]
    exact span

end Snappy.FrameCompress.ARM64
