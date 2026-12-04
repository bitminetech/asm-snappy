import SnappyProofs.FrameUncompress.ARM64CompressedLimits
import SnappyProofs.FrameUncompress.ARM64PackedTrace
import SnappyProofs.FrameUncompress.ARM64RawBody

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyReference
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 25000
set_option maxHeartbeats 7700000

def compressedSetupTrace (origin : Invocation) (used size : Nat) : List Access :=
  sequentialFetch origin.code [40, 41, 42, 43, 44, 45] ++ dataBodyTrace origin used size

def compressedGuardTrace (base : Addr) (declared : Nat) : List Access :=
  sequentialFetch base (if 65536 < declared then [77, 78] else [77, 78, 79, 80, 81])

def afterElementsTrace (origin : Invocation) (previous : Nat) (rest elements : List UInt8) (declared : Nat) :
    List Access :=
  match uncompressBlock elements declared with
  | .error _ => []
  | .ok chunk => payloadCheckTrace origin previous (bodyDigest rest) chunk

def CompressedSchedule (origin : Invocation) (used previous size : Nat) (rest : List UInt8) (trace : List Access) : Prop :=
  let setup := compressedSetupTrace origin used size
  if size < 4 then trace = setup else
    let input := readChunkBytes origin (used + 8) (size - 4)
    let opened := setup ++ preambleSchedule origin used input
    match readLength input with
    | none => trace = opened
    | some (declared, taken) =>
      let beforeBlock := opened ++ compressedGuardTrace origin.code declared
      let available := origin.length - previous
      if 65536 < declared ∨ available < declared then trace = beforeBlock else
        let elements := input.drop taken
        ∃ blockTrace,
          PackedTrace origin (used + 8 + taken) (size - 4 - taken) previous declared elements
            (chunkFlags declared available) blockTrace ∧
          trace = beforeBlock ++ (blockTrace ++ afterElementsTrace origin previous rest elements declared)

theorem compressedSetupPublic {left right : Invocation} (same : PublicEq left right) (used size : Nat) :
    compressedSetupTrace left used size = compressedSetupTrace right used size := by
  simp only [compressedSetupTrace, dataBodyTrace, frameRegion, same.code, same.data, same.stack]

theorem afterElementsPublic {left right : Invocation} (same : PublicEq left right)
    (previous : Nat) (rest elements : List UInt8) (declared : Nat) :
    afterElementsTrace left previous rest elements declared = afterElementsTrace right previous rest elements declared := by
  unfold afterElementsTrace
  cases uncompressBlock elements declared
  · rfl
  · apply payloadCheckTracePublic same

theorem compressedSchedulePublic {left right : Invocation} {used previous size : Nat} {rest : List UInt8}
    {first second : List Access} (same : PublicEq left right) (le : Entry left) (re : Entry right)
    (a : CompressedSchedule left used previous size rest first)
    (b : CompressedSchedule right used previous size rest second) : first = second := by
  have source : readChunkBytes left (used + 8) (size - 4) = readChunkBytes right (used + 8) (size - 4) := by
    simp only [readChunkBytes, same.stream]
  unfold CompressedSchedule at a b
  dsimp only at a b
  rw [compressedSetupPublic same, source, preambleSchedulePublic same, same.code, same.length] at a
  by_cases short : size < 4
  · rw [ite_eq_left short] at a b
    exact a.trans b.symm
  · rw [ite_eq_right short] at a b
    cases parsed : readLength (readChunkBytes right (used + 8) (size - 4)) with
    | none =>
      rw [parsed] at a b
      exact a.trans b.symm
    | some dimensions =>
      obtain ⟨declared, taken⟩ := dimensions
      rw [parsed] at a b
      by_cases reject : 65536 < declared ∨ right.length - previous < declared
      · simp only [ite_eq_left reject] at a b
        exact a.trans b.symm
      · simp only [ite_eq_right reject] at a b
        obtain ⟨firstBlock, firstBody, traceA⟩ := a
        obtain ⟨secondBlock, secondBody, traceB⟩ := b
        have sameBlock := packedTracePublic same le re firstBody secondBody
        rw [traceA, traceB, sameBlock, afterElementsPublic same]

end Snappy.FrameUncompress.ARM64
