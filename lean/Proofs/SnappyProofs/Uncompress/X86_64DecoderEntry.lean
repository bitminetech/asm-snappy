import SnappyProofs.Uncompress.X86_64DecoderLayout

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (CallState Region containsOffset offsetNat distinctAddresses)
open Snappy.GetUncompressedLength.X86_64 (containsTrans validSubregion disjointSubregions)
open Snappy.UncompressBlock.X86_64
  (CallEntry CodeByte SourceHeaderByte OutputHeaderByte SourceByte OutputByte StackByte ValidRegion)

def Placement.sourceSlice (place : Placement) (used : Nat) : Region :=
  ⟨place.input.base + BitVec.ofNat 64 used, place.input.size - used⟩

def Placement.outputSlice (place : Placement) (length : Nat) : Region :=
  ⟨place.output + 24#64, length⟩

private theorem as_valid_region {r : Region} (here : r.valid) : ValidRegion r.base r.size := by
  exact ⟨here.1, fun location ⟨i, inside, same⟩ => same.symm ▸ here.2 i inside⟩

private theorem byte_contained {r : Region} (here : r.valid) {byte : Val}
    (located : Snappy.UncompressBlock.X86_64.Region r.base r.size byte) : r.contains byte 1 := by
  obtain ⟨offset, fits, rfl⟩ := located
  exact containsOffset here (by omega) (by decide)

private theorem boundary_nat {r : Region} (endWithin : r.base.toNat + r.size < 2 ^ 64)
    {offset : Nat} (fits : offset ≤ r.size) :
    (r.base + BitVec.ofNat 64 offset).toNat = r.base.toNat + offset := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : r.base.toNat + offset < 2 ^ 64)]

theorem source_slice_inside {start : Invocation} {used : Nat} (entry : Entry start)
    (usedFits : used ≤ start.place.input.size) :
    start.place.input.contains (start.place.sourceSlice used).base (start.place.sourceSlice used).size := by
  change start.place.input.base.toNat ≤ (start.place.input.base + BitVec.ofNat 64 used).toNat ∧
    (start.place.input.base + BitVec.ofNat 64 used).toNat + (start.place.input.size - used) ≤
      start.place.input.base.toNat + start.place.input.size
  rw [boundary_nat entry.inputEnd usedFits]
  omega

theorem output_slice_inside {start : Invocation} {n : Nat} (entry : Entry start)
    (fits : 24 + n ≤ start.place.capacity) :
    start.place.outputRegion.contains (start.place.outputSlice n).base (start.place.outputSlice n).size := by
  have endWithin := entry.outputEnd
  have jumpFits : 24 ≤ start.place.outputRegion.size := by change 24 ≤ max 8 start.place.capacity; omega
  have translated := boundary_nat endWithin jumpFits
  change start.place.output.toNat ≤ (start.place.output + 24#64).toNat ∧
    (start.place.output + 24#64).toNat + n ≤ start.place.output.toNat + max 8 start.place.capacity
  rw [show (start.place.output + 24#64).toNat = start.place.output.toNat + 24 from translated]
  omega

private theorem decoder_bytecode {start : Invocation} {reader : CallState} {before : Cpu} {n used : Nat}
    (entry : Entry start) (ready : GuardReady start reader before n used)
    (layout : DecoderLayout start before n used)
    (reference : Snappy.ReadLength.X86_64.callReference (readerStart start) reader) :
    Snappy.UncompressBlock.X86_64.ImageLoaded (decoderPreparation before).rip (decoderPreparation before).mem := by
  rw [layout.pc, layout.written, ready.memory, readerMemory entry reference]
  intro site present
  have fits := Snappy.UncompressBlock.X86_64.site_within present
  have preserved := image_after_stack entry (memory := storeStack start.place start.cpu.mem (readerMemoryWrites start))
    (decoder_slot_bounds start n used) (r := start.place.decoderCode) entry.layout.decoderValid
    (entry.stackSeparate _ (by simp)) site.offset site.bytes.length fits
  have original := image_after_stack entry (memory := start.cpu.mem) (returnedWriteBounds start)
    (r := start.place.decoderCode) entry.layout.decoderValid (entry.stackSeparate _ (by simp))
    site.offset site.bytes.length fits
  exact preserved.trans (original.trans (entry.decoderImage site present))

set_option maxHeartbeats 2600000 in
theorem enter_decoder {start : Invocation} {reader : CallState} {before : Cpu} {n used : Nat}
    (entry : Entry start) (ready : GuardReady start reader before n used)
    (layout : DecoderLayout start before n used)
    (parsed : SnappyReference.readLength start.place.bytes = some (n, used))
    (reference : Snappy.ReadLength.X86_64.callReference (readerStart start) reader)
    (direction : (decoderPreparation before).flags.df = false) :
    CallEntry (decoderState start (decoderPreparation before)) := by
  let p := start.place
  let cpu := decoderPreparation before
  have consumed := (Snappy.ReadLength.reference_result_invariants parsed).2.2.2
  have wholeInput := source_slice_inside entry (by rw [← entry.inputSize]; exact consumed)
  have wholeOutput := output_slice_inside entry ready.capacity
  have inputValid := validSubregion entry.inputValid wholeInput
  have outputValid := validSubregion entry.outputValid wholeOutput
  have code := entry.layout.decoderValid
  have descInput := stack_access entry (offset := 8) (width := 16) (by decide) (by decide)
  have descOutput := stack_access entry (offset := 24) (width := 16) (by decide) (by decide)
  have descStack := stack_access entry (offset := 0) (width := 8) (by decide) (by decide)
  have stackZero : p.slot 0 = p.frame := by simp [Placement.slot]
  have sourceSize : Snappy.UncompressBlock.X86_64.sourceSize cpu = (p.sourceSlice used).size := by
    rw [layout.inputSize, entry.inputSize]
    rfl
  have iHeader : ∀ a, SourceHeaderByte cpu a → (p.span 8).contains a 1 := by
    intro a h
    apply byte_contained (validSubregion (inner := p.span 8) entry.stackValid descInput)
    unfold SourceHeaderByte at h
    rwa [layout.inputDescriptor] at h
  have oHeader : ∀ a, OutputHeaderByte cpu a → (p.span 24).contains a 1 := by
    intro a h
    apply byte_contained (validSubregion (inner := p.span 24) entry.stackValid descOutput)
    unfold OutputHeaderByte at h
    rwa [layout.outputDescriptor] at h
  have inCode : ∀ a, CodeByte cpu a → p.decoderCode.contains a 1 := by
    intro a h
    apply byte_contained code
    unfold CodeByte at h
    rwa [layout.pc] at h
  have inInput : ∀ a, SourceByte cpu a → (p.sourceSlice used).contains a 1 := by
    intro a h
    apply byte_contained inputValid
    unfold SourceByte at h
    rwa [layout.inputBase, sourceSize] at h
  have inOutput : ∀ a, OutputByte cpu a → (p.outputSlice n).contains a 1 := by
    intro a h
    apply byte_contained outputValid
    unfold OutputByte at h
    rwa [layout.outputBase, layout.outputSize] at h
  have inStack : ∀ a, StackByte cpu a → (p.word 0).contains a 1 := by
    intro a h
    apply byte_contained (validSubregion (inner := p.word 0) entry.stackValid descStack)
    unfold StackByte at h
    rwa [layout.stack, ← stackZero] at h
  have restoreWithin : p.wrapperCode.contains (p.code + 106#64) 1 :=
    containsOffset entry.layout.wrapperValid (offset := 106) (by change 106 + 1 ≤ 143; decide) (by decide)
  have finalSub : p.outputRegion.disjoint p.stack :=
    Snappy.GetUncompressedLength.X86_64.disjointSymm (entry.stackSeparate _ (by simp [p]))
  refine
    { running := layout.running
      code := decoder_bytecode entry ready layout reference
      codeExtent := ?_
      srcHeaderExtent := ?_
      dstHeaderExtent := ?_
      sourceExtent := ?_
      outputExtent := ?_
      stackExtent := ?_
      sourceEnd := ?_
      outputEnd := ?_
      stackEnd := ?_
      sourceHeaderAligned := ?_
      outputHeaderAligned := ?_
      stackAligned := ?_
      directionClear := direction
      read := ?_
      write := ?_
      readOutput := ?_
      execute := ?_
      stackReturnCanonical := ?_
      stackReturnExecutable := ?_
      stackReturnOutside := ?_
      outputSeparate := ?_ }
  · change ValidRegion cpu.rip 385
    rw [layout.pc]
    exact as_valid_region code
  · change ValidRegion (Snappy.UncompressBlock.X86_64.sourceHeader cpu) 16
    rw [layout.inputDescriptor]
    exact as_valid_region (validSubregion (inner := p.span 8) entry.stackValid descInput)
  · change ValidRegion (Snappy.UncompressBlock.X86_64.outputHeader cpu) 16
    rw [layout.outputDescriptor]
    exact as_valid_region (validSubregion (inner := p.span 24) entry.stackValid descOutput)
  · change ValidRegion (Snappy.UncompressBlock.X86_64.sourceBase cpu) (Snappy.UncompressBlock.X86_64.sourceSize cpu)
    rw [layout.inputBase, sourceSize]
    exact as_valid_region inputValid
  · change ValidRegion (Snappy.UncompressBlock.X86_64.outputBase cpu) (Snappy.UncompressBlock.X86_64.outputSize cpu)
    rw [layout.outputBase, layout.outputSize]
    exact as_valid_region outputValid
  · change ValidRegion cpu.regs.rsp 8
    rw [layout.stack, ← stackZero]
    exact as_valid_region (validSubregion (inner := p.word 0) entry.stackValid descStack)
  · change (Snappy.UncompressBlock.X86_64.sourceBase cpu).toNat + Snappy.UncompressBlock.X86_64.sourceSize cpu < _
    rw [layout.inputBase, sourceSize]
    have limit := wholeInput.2
    have endLimit := entry.inputEnd
    exact Nat.lt_of_le_of_lt limit endLimit
  · change (Snappy.UncompressBlock.X86_64.outputBase cpu).toNat + Snappy.UncompressBlock.X86_64.outputSize cpu < _
    rw [layout.outputBase, layout.outputSize]
    exact Nat.lt_of_le_of_lt wholeOutput.2 entry.outputEnd
  · change cpu.regs.rsp.toNat + 8 < 2 ^ 64
    rw [layout.stack]
    have fits := entry.stackTop
    omega
  · change (Snappy.UncompressBlock.X86_64.sourceHeader cpu).toNat % 8 = 0
    rw [layout.inputDescriptor, stack_nat entry (by decide)]
    have aligned := entry.stackAlign
    omega
  · change (Snappy.UncompressBlock.X86_64.outputHeader cpu).toNat % 8 = 0
    rw [layout.outputDescriptor, stack_nat entry (by decide)]
    have aligned := entry.stackAlign
    omega
  · change cpu.regs.rsp.toNat % 16 = 8
    rw [layout.stack]
    exact entry.stackAlign
  · intro a covered
    rcases covered with h | h | h | h
    · exact ⟨p.stack, entry.readable _ (by simp [p]), containsTrans descInput (iHeader a h)⟩
    · exact ⟨p.stack, entry.readable _ (by simp [p]), containsTrans descOutput (oHeader a h)⟩
    · exact ⟨p.input, entry.readable _ (by simp [p]), containsTrans wholeInput (inInput a h)⟩
    · exact ⟨p.stack, entry.readable _ (by simp [p]), containsTrans descStack (inStack a h)⟩
  · intro a covered
    exact ⟨p.outputRegion, entry.writable.1, containsTrans wholeOutput (inOutput a covered)⟩
  · intro a covered
    exact ⟨p.outputRegion, entry.readable _ (by simp [p]), containsTrans wholeOutput (inOutput a covered)⟩
  · intro a covered
    exact ⟨p.decoderCode, entry.mapping _ (by simp [p]), inCode a covered⟩
  · change canonical (Snappy.UncompressBlock.X86_64.callerLink cpu) = true
    rw [layout.link]
    exact entry.layout.wrapperValid.2 106 (by change 106 < 143; decide)
  · change ∃ area, start.grants.execute area ∧
      area.contains (Snappy.UncompressBlock.X86_64.callerLink cpu) 1
    rw [layout.link]
    exact ⟨p.wrapperCode, entry.mapping _ (by simp [p]), restoreWithin⟩
  · change ¬ CodeByte cpu (Snappy.UncompressBlock.X86_64.callerLink cpu)
    rw [layout.link]
    exact fun present => distinctAddresses entry.layout.wrapperDecoder restoreWithin (inCode _ present)
  · intro a written overlaps
    have output := containsTrans wholeOutput (inOutput a written)
    rcases overlaps with h | h | h | h | h
    · exact distinctAddresses (entry.outputSeparate _ (by simp [p])) output (inCode a h)
    · exact distinctAddresses finalSub output (containsTrans descInput (iHeader a h))
    · exact distinctAddresses finalSub output (containsTrans descOutput (oHeader a h))
    · exact distinctAddresses (entry.outputSeparate _ (by simp)) output (containsTrans wholeInput (inInput a h))
    · exact distinctAddresses finalSub output (containsTrans descStack (inStack a h))

end Snappy.Uncompress.X86_64
