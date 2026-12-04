import SnappyProofs.Compress.RISCV64CalleeGrants
import SnappyProofs.Compress.RISCV64Prefix

noncomputable section

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

namespace Snappy.Compress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Region containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat containsSubregion)
theorem containedRegionValid {small large : Region} (enclosed : large.contains small.base small.size)
    (valid : large.valid) : small.valid := by
  unfold Region.contains at enclosed
  unfold Region.valid at valid ⊢
  omega

theorem disjointEnclosed {small large other : Region} (enclosed : large.contains small.base small.size)
    (apart : large.disjoint other) : small.disjoint other := by
  unfold Region.disjoint at apart ⊢
  unfold Region.contains at enclosed
  rcases apart with noneOuter | noneOther | lower | upper
  · exact .inl (by omega)
  · exact .inr (.inl noneOther)
  · exact .inr (.inr (.inl (by omega)))
  · exact .inr (.inr (.inr (by omega)))

theorem chunkLength (p : Placement) (processed : Nat) :
    ((p.bytes.drop processed).take (chunkSize p processed)).length = chunkSize p processed := by
  rw [List.length_take, List.length_drop]
  exact Nat.min_eq_left (Nat.min_le_left _ _)

theorem chunkSize_positive (p : Placement) (processed : Nat) (remaining : processed < p.bytes.length) :
    0 < chunkSize p processed := by
  unfold chunkSize
  omega

theorem inputPayloadWithin {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (nonempty : 0 < start.place.bytes.length) :
    start.place.input.contains start.place.payload.base start.place.payload.size := by
  have header := entry.inputGeometric
  exact containsOffset (entry.valid start.place.input (by simp))
    (by change start.place.offset + start.place.bytes.length ≤ start.place.input.size; omega)
    nonempty

theorem outputPayloadWithin {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (enough : requiredCapacity start.place ≤ start.place.outputCapacity) :
    start.place.output.contains start.place.outputPayload.base start.place.outputPayload.size := by
  have capacity := entry.outputGeometric.2
  have minimum : 56 ≤ requiredCapacity start.place := by unfold requiredCapacity; omega
  exact containsOffset (entry.valid start.place.output (by simp))
    (by change 24 + (start.place.outputCapacity - 24) ≤ start.place.output.size; omega)
    (by change 0 < start.place.outputCapacity - 24; omega)

theorem descriptorStack {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (cur : Cursor start) (processed written : Nat) :
    start.place.fullStack.contains (encoderCall start cur processed written).spanRegion.base
      (encoderCall start cur processed written).spanRegion.size :=
  stackWithin entry (by decide : 88 + 16 ≤ 112) (by decide : 0 < 16)

theorem encoderFrameWithin {start : Invocation}
    (cur : Cursor start) (processed written : Nat) (stack : cur.cpu.reg 2#5 = start.place.stackBase) :
    start.place.fullStack.contains (encoderCall start cur processed written).stackRegion.base
      (encoderCall start cur processed written).stackRegion.size := by
  change start.place.fullStack.contains (cur.cpu.reg 2#5 - 96#64) 96
  rw [stack]
  change start.place.fullStack.contains start.place.fullStack.base 96
  exact ⟨Nat.le_refl _, Nat.add_le_add_left (by decide : 96 ≤ 208) _⟩

theorem transfer {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (cur : Cursor start) (processed written : Nat) (remaining : processed < start.place.bytes.length)
    (padding : written + (3 + chunkSize start.place processed + chunkSize start.place processed / 6) ≤
      start.place.outputCapacity - 24)
    (allowed : ProducesOutput start.place) (stack : cur.cpu.reg 2#5 = start.place.stackBase) :
    Transfer start (encoderCall start cur processed written) := by
  have minimum : 56 ≤ requiredCapacity start.place := by unfold requiredCapacity; omega
  have capacity := allowed.2.2
  have count := chunkSize_positive start.place processed remaining
  have stored : start.place.payload.valid :=
    containedRegionValid (inputPayloadWithin entry (by omega)) (entry.valid start.place.input (by simp))
  refine ⟨rfl, ?_, descriptorStack entry _ _ _, stackWithin entry (by decide : 80 + 8 ≤ 112) (by decide : 0 < 8),
    encoderFrameWithin _ _ _ stack, ?_, rfl, allowed.2.1, allowed⟩
  · change start.place.payload.contains (start.place.payload.base + BitVec.ofNat 64 processed)
      (((start.place.bytes.drop processed).take (chunkSize start.place processed)).length)
    rw [chunkLength]
    exact containsOffset stored (by
      change processed + chunkSize start.place processed ≤ start.place.bytes.length
      have fits := Nat.min_le_left (start.place.bytes.length - processed) 65536
      unfold chunkSize
      omega) count
  · change start.place.outputPayload.contains (start.place.outputPayload.base + BitVec.ofNat 64 written)
      (3 + (((start.place.bytes.drop processed).take (chunkSize start.place processed)).length) +
        (((start.place.bytes.drop processed).take (chunkSize start.place processed)).length) / 6)
    rw [chunkLength]
    exact containsOffset (payloadValid entry (by omega)) padding (by omega)

end Snappy.Compress.RISCV64
