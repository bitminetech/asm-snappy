import SnappyProofs.FrameCompress.RISCV64VarintFrame
import SnappyProofs.FrameCompress.RISCV64CRCInput

noncomputable section

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Region containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat containsSubregion)
open Snappy.FrameCompress (preamble)

def rawTarget (p : Placement) (width : Nat) : Addr :=
  preambleAt p + BitVec.ofNat 64 (preamble width).length

def rawCall {s : Invocation} (cur : Cursor s) (position width : Nat) : Encoder.Call :=
  ⟨blockBase s.place.code, s.place.stackAt 80, s.place.stackAt 104,
    chunkAddress s.place position, rawTarget s.place width, s.place.scratch.base + 8#64,
    (s.place.bytes.drop position).take width, cur.machine, cur.cpu, cur.memory⟩

structure RawReady (s : Invocation) (cur : Cursor s) (position width : Nat) : Prop where
  pc : cur.cpu.pc = blockBase s.place.code
  returnPC : cur.cpu.reg 1 = s.place.code + 208#64
  stack : cur.cpu.reg 2 = s.place.stackBase
  arguments : cur.cpu.reg 10 = s.place.stackAt 80 ∧
    cur.cpu.reg 11 = s.place.scratch.base + 8#64 ∧ cur.cpu.reg 12 = s.place.stackAt 104
  descriptor : cur.memory.read64 (s.place.stackAt 80) = chunkAddress s.place position
  count : (cur.memory.read64 (s.place.stackAt 88)).toNat = width
  cursor : cur.memory.read64 (s.place.stackAt 104) = rawTarget s.place width
  widthRange : 0 < width ∧ width ≤ 65536
  input : position + width ≤ s.place.bytes.length
  space : ProducesOutput s.place

def scratchData (p : Placement) : Region := ⟨p.scratch.base + 8#64, 109264⟩

structure RawGeometry (p : Placement) (raw : Encoder.Call) : Prop where
  input : p.input.contains raw.inputRegion.base raw.inputRegion.size
  payload : p.payload.contains raw.inputRegion.base raw.inputRegion.size
  descriptor : p.fullStack.contains raw.spanRegion.base raw.spanRegion.size
  cursor : p.fullStack.contains raw.cursorRegion.base raw.cursorRegion.size
  stack : p.fullStack.contains raw.stackRegion.base raw.stackRegion.size
  table : (scratchData p).contains raw.scratchRegion.base raw.scratchRegion.size
  target : (scratchData p).contains raw.targetRegion.base raw.targetRegion.size
  scratch : p.scratch.contains (scratchData p).base (scratchData p).size
  cursorDescriptor : raw.cursorRegion.disjoint raw.spanRegion
  stackDescriptor : raw.stackRegion.disjoint raw.spanRegion
  stackCursor : raw.stackRegion.disjoint raw.cursorRegion
  tableTarget : raw.scratchRegion.disjoint raw.targetRegion

private theorem endpoint (r : Region) (fits : r.valid) {offset size : Nat}
    (inside : offset + size ≤ r.size) (positive : 0 < size) :
    (r.base + BitVec.ofNat 64 offset).toNat = r.base.toNat + offset :=
  byteOffsetNat fits (by omega)

theorem raw_input_length {s : Invocation} {cur : Cursor s} {position width : Nat}
    (ready : RawReady s cur position width) : (rawCall cur position width).input.length = width := by
  simp only [rawCall, List.length_take, List.length_drop]
  have fits := ready.input
  omega

theorem rawGeometry {s : Invocation} {image : Encoder.Image} (entry : Entry image s)
    {cur : Cursor s} {position width : Nat} (ready : RawReady s cur position width) :
    RawGeometry s.place (rawCall cur position width) := by
  let raw := rawCall cur position width
  have count := raw_input_length ready
  have positive := ready.widthRange.1
  have bounded := ready.widthRange.2
  have dataFit := ready.input
  have pad := Snappy.FrameCompress.preamble_size width bounded
  have frame := stackValid entry
  have ⟨base, top⟩ := stackGeometry entry
  have domain := entry.valid s.place.input (by simp)
  have payload := (input_geometric entry).1
  have scratch := entry.valid s.place.scratch (by simp)
  have scratchRegion : (scratchData s.place).valid := scratch_native entry ready.space
  have sCap := entry.scratchGeometric
  have enough := ready.space.1
  have iCap := entry.inputGeometric
  have widthFit : 32768 + (preamble width).length + (3 + width + width / 6) ≤ 109264 := by omega
  have payloadWithin : s.place.payload.contains raw.inputRegion.base raw.inputRegion.size := by
    change s.place.payload.contains (s.place.payload.base + BitVec.ofNat 64 position) raw.input.length
    rw [count]
    exact containsOffset payload dataFit positive
  have inputWithin : s.place.input.contains s.place.payload.base s.place.payload.size := by
    change s.place.input.contains (s.place.input.base + BitVec.ofNat 64 s.place.offset) s.place.bytes.length
    exact containsOffset domain (by omega) (by omega)
  have withinInput : s.place.input.contains raw.inputRegion.base raw.inputRegion.size := by
    exact containsSubregion inputWithin payloadWithin
  have stackWithinRaw : s.place.fullStack.contains raw.stackRegion.base raw.stackRegion.size := by
    change s.place.fullStack.contains (cur.cpu.reg 2 - 96#64) 96
    rw [ready.stack]
    unfold Region.contains
    change s.place.fullStack.base.toNat ≤ s.place.fullStack.base.toNat ∧
      s.place.fullStack.base.toNat + 96 ≤ s.place.fullStack.base.toNat + 208
    omega
  have targetAddress : raw.targetRegion.base = (scratchData s.place).base +
      BitVec.ofNat 64 (32768 + (preamble width).length) := by
    change s.place.scratch.base + 32776#64 + BitVec.ofNat 64 (preamble width).length =
      s.place.scratch.base + 8#64 + BitVec.ofNat 64 (32768 + (preamble width).length)
    have offset : s.place.scratch.base + 8#64 + BitVec.ofNat 64 32768 = s.place.scratch.base + 32776#64 := by
      rw [BitVec.add_assoc, show 8#64 + BitVec.ofNat 64 32768 = 32776#64 by decide +kernel]
    simp only [BitVec.ofNat_add, ← BitVec.add_assoc, offset]
  have targetSize : raw.targetRegion.size = 3 + width + width / 6 := by
    change 3 + raw.input.length + raw.input.length / 6 = _
    rw [count]
  have targetWithin : (scratchData s.place).contains raw.targetRegion.base raw.targetRegion.size := by
    rw [targetAddress, targetSize]
    exact containsOffset scratchRegion widthFit (by omega)
  have tableWithin : (scratchData s.place).contains raw.scratchRegion.base raw.scratchRegion.size := by
    change (scratchData s.place).contains (scratchData s.place).base 32768
    unfold Region.contains
    change (scratchData s.place).base.toNat ≤ (scratchData s.place).base.toNat ∧
      (scratchData s.place).base.toNat + 32768 ≤ (scratchData s.place).base.toNat + 109264
    omega
  have sourceStack : raw.spanRegion.base.toNat = s.place.stackBase.toNat + 80 :=
    byteOffsetNat frame (by change 80 < 112; decide)
  have cursorStack : raw.cursorRegion.base.toNat = s.place.stackBase.toNat + 104 :=
    byteOffsetNat frame (by change 104 < 112; decide)
  have lowerStack : raw.stackRegion.base.toNat = s.place.stackBase.toNat - 96 := by
    change (cur.cpu.reg 2 - 96#64).toNat = _
    rw [ready.stack]
    exact base
  have targetNat : raw.targetRegion.base.toNat = (scratchData s.place).base.toNat +
      (32768 + (preamble width).length) := by
    have before : 32768 + (preamble width).length < 109264 := by
      have padBound : (preamble width).length ≤ 3 := pad
      omega
    rw [targetAddress, byteOffsetNat scratchRegion before]
  refine ⟨withinInput, payloadWithin, stackWithin entry (index := 80) (width := 16) (by decide) (by decide),
    stackWithin entry (index := 104) (width := 8) (by decide) (by decide), stackWithinRaw, tableWithin, targetWithin,
    containsOffset scratch (offset := 8) (width := 109264) (by omega) (by decide), ?_, ?_, ?_, ?_⟩
  · exact .inr (.inr (.inr (by rw [cursorStack, sourceStack]; change _ + 16 ≤ _; omega)))
  · exact .inr (.inr (.inl (by rw [lowerStack, sourceStack]; have sp := entry.stackBefore; change s.place.stackBase.toNat - 96 + 96 ≤ s.place.stackBase.toNat + 80; omega)))
  · exact .inr (.inr (.inl (by rw [lowerStack, cursorStack]; have sp := entry.stackBefore; change s.place.stackBase.toNat - 96 + 96 ≤ s.place.stackBase.toNat + 104; omega)))
  · exact .inr (.inr (.inl (by
      rw [targetNat]
      change (scratchData s.place).base.toNat + 32768 ≤ _
      omega)))

end Snappy.FrameCompress.RISCV64
