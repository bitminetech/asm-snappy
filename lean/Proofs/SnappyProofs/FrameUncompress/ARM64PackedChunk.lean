import SnappyProofs.FrameUncompress.ARM64CompressedLimits
import SnappyProofs.FrameUncompress.ARM64BlockSlices

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyReference SnappyProofs.ARM64Memory
open Snappy.ReadLength.ARM64 (containsOffset)
open Snappy.UncompressBlock.ARM64 (sourceBytes)

set_option maxRecDepth 24000
set_option maxHeartbeats 7200000

private theorem asWord {word : Addr} {n : Nat} (value : word.toNat = n) : word = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← value, Nat.mod_eq_of_lt word.isLt]

theorem packedChunkSlices {origin : Invocation} {s : State} {used size declared count : Nat}
    {out : ByteArray} (pre : ParsedAt origin s used out size declared count
      (readChunkBytes origin (used + 8) (size - 4)))
    (fits : out.size + declared ≤ origin.length) :
    BlockSlices origin s (used + 8 + count) (size - 4 - count) out.size declared := by
  have sizeOk := pre.inSource
  have embedded := pre.hasChecksum
  have data := Snappy.ReadLength.reference_result_invariants pre.parsed
  have total : (readChunkBytes origin (used + 8) (size - 4)).length = size - 4 :=
    dataSliceSize (by omega)
  have countOk : count ≤ size - 4 := by rw [← total]; exact data.2.2.2
  have savedSize := pre.sizeWord
  have preambleSize := pre.count
  have bound : (s.readReg64 .x5).toNat ≤ (s.mem.read64 (s.sp + 104#64)).toNat := by omega
  have input : elementAddress s = origin.data + BitVec.ofNat 64 (used + 8 + count) := by
    rw [elementAddress, pre.beginWord, asWord pre.count, BitVec.add_assoc, ← BitVec.ofNat_add]
  have elements : (elementCount s).toNat = size - 4 - count := by
    rw [elementCount, BitVec.toNat_sub_of_le bound, savedSize, preambleSize]
  have outBase : s.readReg64 .x27 = origin.output + 24#64 := pre.ready.outputData
  have outUsed : (s.readReg64 .x25).toNat = out.size := pre.ready.produced
  have target : chunkOutput s = origin.output + BitVec.ofNat 64 (24 + out.size) := by
    rw [chunkOutput, outBase, asWord outUsed, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨liveFrameOf pre.ready, pre.ready.memory, input, elements, target, pre.declaredValue, by omega, ?_⟩
  have capacity := pre.ready.enough
  change 24 + out.size + declared ≤ max 8 origin.capacity
  omega

theorem packedChunkBytes {origin : Invocation} {s : State} {used size declared count : Nat}
    {out : ByteArray} (entry : Entry origin)
    (pre : ParsedAt origin s used out size declared count (readChunkBytes origin (used + 8) (size - 4)))
    (range : BlockSlices origin s (used + 8 + count) (size - 4 - count) out.size declared) :
    sourceBytes (blockState origin.code s) = (readChunkBytes origin (used + 8) (size - 4)).drop count := by
  let payload := readChunkBytes origin (used + 8 + count) (size - 4 - count)
  have equivalent : payload = (readChunkBytes origin (used + 8) (size - 4)).drop count := by
    simp only [payload, readChunkBytes, List.drop_take, List.drop_drop]
  rw [← equivalent]
  have grants := blockGrantsFromSlices entry range
  apply blockSourceList grants
  · rw [range.sourceSize]
    exact dataSliceSize range.sourceRoom
  · intro i within
    rw [range.sourcePointer, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [inputSliceByte range.sourceRoom within]
    exact mappedInputByte entry pre.ready.memory _ _

theorem decodedLength {payload : List UInt8} {declared : Nat} {out : ByteArray}
    (ok : uncompressBlock payload declared = .ok out) : out.size = declared := by
  unfold uncompressBlock at ok
  cases decode : EthLib.Networking.Snappy.decompressElements declared payload ByteArray.empty payload.length with
  | error reason => simp [decode, bind, Except.bind, Except.mapError] at ok
  | ok bytes =>
    by_cases sizeEq : bytes.size = declared <;> simp [decode, bind, Except.bind, Except.mapError, sizeEq] at ok
    rw [← ok]
    exact sizeEq

end Snappy.FrameUncompress.ARM64
