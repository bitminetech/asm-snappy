import SnappyProofs.Compress.RISCV64CalleeReplay

noncomputable section

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

namespace Snappy.Compress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Region containsOffset separatedPoint)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat containsSubregion)
open SnappyProofs.ARM64Memory

theorem encoderRetainsFrame {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (cur : Cursor start) (processed written : Nat)
    (shape : Transfer start (encoderCall start cur processed written))
    (regs : SuccessRegisters start.place cur.cpu)
    (allowed : requiredCapacity start.place ≤ start.place.outputCapacity)
    (saved : FrameSaved start cur.memory) (after : Cursor start) (encoded : ByteArray) (trace : List Event)
    (returned : EncoderReturned start raw (encoderCall start cur processed written) after encoded trace) :
    FrameSaved start after.memory := by
  let call := encoderCall start cur processed written
  have all := allocationPairs entry
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at all
  have outputStack := all.2.1 start.place.fullStack (.inr rfl)
  have scratchStack := all.2.2.1 start.place.fullStack rfl
  have payload := outputPayloadWithin entry allowed
  have storeBytes := actualPatchWithin returned.bound
  have valid := Snappy.Compress.RISCV64.stackValid entry
  intro slot before
  rw [← saved slot before]
  apply read64_eq_of_cells
  intro i small
  let place := start.place.stackAt (8 * slot + i)
  have addr : start.place.stackAt (8 * slot) + BitVec.ofNat 64 i = place := stackAt_add _ _ _
  rw [addr]
  apply (returned.outside _ ?_).1
  have within : start.place.fullStack.contains place 1 :=
    stackWithin entry (by omega : 8 * slot + i + 1 ≤ 112) (by decide)
  have byteAt : place.toNat = start.place.stackBase.toNat + 8 * slot + i := by
    change (start.place.stack.base + BitVec.ofNat 64 (8 * slot + i)).toNat = _
    rw [byteOffsetNat valid (by change 8 * slot + i < 112; omega)]
    change start.place.stackBase.toNat + (8 * slot + i) = _
    omega
  intro changed
  rcases changed with cursor | scratch | frame | target
  · unfold Region.contains at cursor
    change (start.place.stackAt 80).toNat ≤ place.toNat ∧ _ at cursor
    have base : (start.place.stackAt 80).toNat = start.place.stackBase.toNat + 80 :=
      byteOffsetNat valid (by decide : 80 < 112)
    omega
  · have belongs := containsSubregion (tableWithin entry shape.scratchReady)
        (shape.scratch ▸ scratch)
    exact separatedPoint scratchStack belongs within
  · change (cur.cpu.reg 2#5 - 96#64).toNat ≤ place.toNat ∧
        place.toNat + 1 ≤ (cur.cpu.reg 2#5 - 96#64).toNat + 96 at frame
    have kept : cur.cpu.reg 2#5 = start.place.stackBase := regs.stack
    rw [kept, BitVec.toNat_sub_of_le (by change 96 ≤ start.place.stackBase.toNat; exact entry.stackBefore)] at frame
    change start.place.stackBase.toNat - 96 ≤ place.toNat ∧
      place.toNat + 1 ≤ start.place.stackBase.toNat - 96 + 96 at frame
    have stack := entry.stackBefore
    omega
  · have target' := containsSubregion shape.target (containsSubregion storeBytes target)
    exact separatedPoint outputStack (containsSubregion payload target') within

theorem encoderKeepsOlderBytes {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (cur : Cursor start) (processed written : Nat) (shape : Transfer start (encoderCall start cur processed written))
    (allowed : requiredCapacity start.place ≤ start.place.outputCapacity)
    (writtenInside : written < start.place.outputPayload.size)
    (after : Cursor start) (encoded : ByteArray) (trace : List Event)
    (returned : EncoderReturned start raw (encoderCall start cur processed written) after encoded trace)
    (i : Nat) (before : i < written) :
    after.memory.read8 (start.place.outputPayload.base + BitVec.ofNat 64 i) =
      cur.memory.read8 (start.place.outputPayload.base + BitVec.ofNat 64 i) := by
  let call := encoderCall start cur processed written
  have all := allocationPairs entry
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at all
  have outScratch := all.2.1 start.place.scratch (.inl rfl)
  have outStack := all.2.1 start.place.fullStack (.inr rfl)
  have valid := payloadValid entry (by
    have minimum : 56 ≤ requiredCapacity start.place := by unfold requiredCapacity; omega
    omega)
  have inPayload := containsOffset valid (by omega : i + 1 ≤ start.place.outputPayload.size) (by decide)
  have inOutput := containsSubregion (outputPayloadWithin entry allowed) inPayload
  have outside : ¬ChangedByEncoder call encoded (start.place.outputPayload.base + BitVec.ofNat 64 i) := by
    intro changed
    rcases changed with cursor | scratch | stack | output
    · exact separatedPoint outStack inOutput (containsSubregion shape.cursor cursor)
    · exact separatedPoint outScratch inOutput
        (containsSubregion (tableWithin entry shape.scratchReady) (shape.scratch ▸ scratch))
    · exact separatedPoint outStack inOutput (containsSubregion shape.stack stack)
    · unfold Region.contains at output
      change (start.place.outputPayload.base + BitVec.ofNat 64 written).toNat ≤
        (start.place.outputPayload.base + BitVec.ofNat 64 i).toNat ∧ _ at output
      rw [byteOffsetNat valid writtenInside, byteOffsetNat valid (by omega : i < start.place.outputPayload.size)] at output
      omega
  unfold Arm64.Memory.read8
  rw [(returned.outside _ outside).1]
  rfl

end Snappy.Compress.RISCV64
