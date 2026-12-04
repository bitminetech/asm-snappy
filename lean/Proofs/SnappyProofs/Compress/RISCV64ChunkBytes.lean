import SnappyProofs.Compress.RISCV64ChunkReplay

noncomputable section

set_option maxRecDepth 8000

namespace Snappy.Compress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Region containsOffset separatedPoint)
open Snappy.GetUncompressedLength.RISCV64 (containsSubregion)
open SnappyProofs.ARM64Memory

theorem packOutsideStack {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (processed : Nat)
    (mem : Memory) (addr : Addr) (outside : ¬start.place.fullStack.contains addr 1) :
    (packMemory start.place processed mem).cells addr = mem.cells addr := by
  unfold packMemory
  have separate (slot : Nat) (fit : slot + 8 ≤ 112) :
      ∀ i < 8, addr ≠ start.place.stackAt slot + BitVec.ofNat 64 i := by
    intro i small bad
    apply outside
    rw [bad, stackAt_add]
    exact stackWithin entry (by omega : slot + i + 1 ≤ 112) (by decide)
  rw [write64_cells_outside _ _ _ _ (separate 96 (by decide)),
    write64_cells_outside _ _ _ _ (separate 88 (by decide))]

theorem chunkKeepsPrefix {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    {before caller after : Cursor start} {processed written : Nat} {bytes : ByteArray} {trace : List Event}
    (part : ChunkStep start raw before caller after processed written bytes trace)
    (previous : caller.memory = packMemory start.place processed before.memory)
    (allowed : ProducesOutput start.place) (i : Nat) (prior : i < written)
    (writtenInside : written < start.place.outputPayload.size) :
    after.memory.read8 (start.place.outputPayload.base + BitVec.ofNat 64 i) =
      before.memory.read8 (start.place.outputPayload.base + BitVec.ofNat 64 i) := by
  obtain ⟨middle, result, _, mem⟩ := part.callResult
  rw [← mem, encoderKeepsOlderBytes entry caller processed written part.callShape allowed.2.2
    writtenInside middle bytes trace result i prior, previous]
  have minimum : 56 ≤ requiredCapacity start.place := by unfold requiredCapacity; omega
  have capacity := allowed.2.2
  have valid := payloadValid entry (by omega)
  have inPayload := containsOffset valid (by omega : i + 1 ≤ start.place.outputPayload.size) (by decide)
  have inOutput := containsSubregion (outputPayloadWithin entry capacity) inPayload
  have away : ¬start.place.fullStack.contains (start.place.outputPayload.base + BitVec.ofNat 64 i) 1 := by
    intro stack
    exact separatedPoint (outputStackSeparate entry) inOutput stack
  unfold Arm64.Memory.read8
  rw [packOutsideStack entry processed before.memory _ away]

theorem chunkNewBytes {start : Invocation} {raw : Encoder.Image}
    {before caller after : Cursor start} {processed written : Nat} {bytes : ByteArray} {trace : List Event}
    (part : ChunkStep start raw before caller after processed written bytes trace)
    (i : Nat) (b : UInt8) (picked : bytes.toList[i]? = some b) :
    after.memory.read8 (start.place.outputPayload.base + BitVec.ofNat 64 (written + i)) = b.toBitVec := by
  obtain ⟨middle, result, _, memory⟩ := part.callResult
  rw [← memory, BitVec.ofNat_add, ← BitVec.add_assoc]
  exact result.written i b picked

end Snappy.Compress.RISCV64
