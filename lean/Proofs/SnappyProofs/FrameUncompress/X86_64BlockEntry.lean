import SnappyProofs.FrameUncompress.X86_64ReaderEntry
import SnappyProofs.UncompressBlock.X86_64Outcome

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Region containsOffset distinctAddresses)
open Snappy.GetUncompressedLength.X86_64 (containsTrans validSubregion disjointSymm)

namespace Decoder

open Snappy.UncompressBlock.X86_64 (CallEntry CallState CodeByte SourceHeaderByte OutputHeaderByte
  SourceByte OutputByte StackByte ValidRegion sourceHeader outputHeader sourceBase sourceSize outputBase outputSize callerLink)

def decoderState (start : Invocation) (cpu : Cpu) : CallState :=
  ⟨cpu, ⟨fun a => start.grants.read ⟨a, 1⟩, fun a => start.grants.exclusiveWrite ⟨a, 1⟩,
    fun a => ∃ code ∈ start.place.codeRegions, code.contains a 1 ∧ start.grants.execute code⟩⟩

structure Ready (start : Invocation) (cpu : Cpu) (src dst : Region) : Prop where
  pc : cpu.rip = blockBase start.place.code
  live : cpu.ms = none
  frame : CellFrame start cpu.mem
  direction : cpu.flags.df = false
  stack : cpu.regs.rsp = start.place.frameStart
  sourceDescriptor : cpu.regs.rdi = start.place.frameStart + 8#64
  outputDescriptor : cpu.regs.rsi = start.place.frameStart + 24#64
  sourceAddress : sourceBase cpu = src.base
  sourceCount : sourceSize cpu = src.size
  outputAddress : outputBase cpu = dst.base
  outputCount : outputSize cpu = dst.size
  inputWithin : start.place.framedBytes.contains src.base src.size
  outputWithin : start.place.outputBytes.contains dst.base dst.size
  returnWord : callerLink cpu = start.place.code + 404#64

theorem preservedImage {start : Invocation} (entry : Entry start) {m : Mem} (frame : CellFrame start m) :
    Snappy.UncompressBlock.X86_64.ImageLoaded (blockBase start.place.code) m := by
  intro row member
  rw [← entry.block row member]
  unfold Snappy.UncompressBlock.X86_64.Site.bytesAt
  simp only [List.length_map, List.length_range]
  apply List.map_congr_left
  intro i listed
  have inRow := List.mem_range.mp listed
  have extent := Snappy.UncompressBlock.X86_64.site_within member
  have code : start.place.blockCode ∈ start.place.codeRegions := by simp [Placement.codeRegions]
  have loaded := containsOffset (entry.codeValid code) (offset := row.offset + i) (width := 1)
    (by change _ ≤ 385; omega) (by decide)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at loaded
  congr 1
  exact frame _ (outsideWrites entry (List.mem_append_left _ code) loaded)

private theorem validRegion {region : Region} (regionValid : region.valid) : ValidRegion region.base region.size := by
  refine ⟨regionValid.1, ?_⟩
  intro address located
  obtain ⟨i, inside, same⟩ := located
  rw [same]
  exact regionValid.2 i inside

private theorem containedByte {region : Region} (valid : region.valid) {a : Val}
    (byte : Snappy.UncompressBlock.X86_64.Region region.base region.size a) :
    region.contains a 1 := by
  obtain ⟨i, within, same⟩ := byte
  rw [same]
  exact containsOffset valid (offset := i) (by omega) (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem typedEntry {start : Invocation} (entry : Entry start) {s : Cpu} {src dst : Region}
    (ready : Ready start s src dst) : CallEntry (decoderState start s) := by
  let p := start.place
  let srcDesc := localSlot p 8 16
  let dstDesc := localSlot p 24 16
  let stackWord : Region := ⟨p.frameStart, 8⟩
  have exec : p.blockCode ∈ p.codeRegions := by simp [p, Placement.codeRegions]
  have wrapper : p.wrapperCode ∈ p.codeRegions := by simp [p, Placement.codeRegions]
  have framed : p.framedBytes ∈ p.borrowed := by simp [p, Placement.borrowed]
  have output : p.outputBytes ∈ p.mutable := by simp [p, Placement.mutable]
  have scratch : p.scratch ∈ p.mutable := by simp [p, Placement.mutable]
  have codeOk := entry.codeValid exec
  have stackMap := entry.mutableValid scratch
  have sourceMap := entry.borrowedValid framed
  have outputMap := entry.mutableValid output
  have source := localOwned entry (offset := 8) (width := 16) (by decide) (by decide)
  have target := localOwned entry (offset := 24) (width := 16) (by decide) (by decide)
  have stack : p.scratch.contains stackWord.base stackWord.size := by
    have owned := localOwned entry (offset := 0) (width := 8) (by decide) (by decide)
    simpa only [localSlot, BitVec.add_zero] using owned
  have srcGood := validSubregion sourceMap ready.inputWithin
  have dstGood := validSubregion outputMap ready.outputWithin
  have srcDescGood := validSubregion (inner := srcDesc) stackMap source
  have dstDescGood := validSubregion (inner := dstDesc) stackMap target
  have stackGood := validSubregion stackMap stack
  have contin := containsOffset (entry.codeValid wrapper) (offset := 404) (width := 1)
    (by change 404 + 1 ≤ 567; decide) (by decide)
  have fromInput (a : Val) (byte : SourceByte s a) : p.framedBytes.contains a 1 := by
    apply containsTrans ready.inputWithin (containedByte srcGood _)
    unfold SourceByte at byte
    rwa [ready.sourceAddress, ready.sourceCount] at byte
  have fromOutput (a : Val) (byte : OutputByte s a) : p.outputBytes.contains a 1 := by
    apply containsTrans ready.outputWithin (containedByte dstGood _)
    unfold OutputByte at byte
    rwa [ready.outputAddress, ready.outputCount] at byte
  have fromCode (a : Val) (byte : CodeByte s a) : p.blockCode.contains a 1 := by
    apply containedByte codeOk
    unfold CodeByte at byte
    rwa [ready.pc] at byte
  have fromSrcDesc (a : Val) (byte : SourceHeaderByte s a) : p.scratch.contains a 1 := by
    apply containsTrans source (containedByte srcDescGood _)
    unfold SourceHeaderByte sourceHeader at byte
    rwa [ready.sourceDescriptor] at byte
  have fromDstDesc (a : Val) (byte : OutputHeaderByte s a) : p.scratch.contains a 1 := by
    apply containsTrans target (containedByte dstDescGood _)
    unfold OutputHeaderByte outputHeader at byte
    rwa [ready.outputDescriptor] at byte
  have fromStack (a : Val) (byte : StackByte s a) : p.scratch.contains a 1 := by
    apply containsTrans stack (containedByte stackGood _)
    unfold StackByte at byte
    rwa [ready.stack] at byte
  have lowInput := entry.mapped p.framedBytes (List.mem_append_left _ (List.mem_append_right _ framed))
  have lowOutput := entry.mapped p.outputBytes (List.mem_append_right _ output)
  have align := entry.stackAligned
  have frameSize := entry.frameMapped
  have sourceBound := ready.inputWithin.2
  have outputBound := ready.outputWithin.2
  have outputStack := disjointSymm ((List.pairwise_cons.mp entry.disjointOwned).1 p.outputBytes (by simp [p]))
  refine
    { running := ready.live
      code := ready.pc.symm ▸ preservedImage entry ready.frame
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
      directionClear := ready.direction
      read := ?_
      write := ?_
      readOutput := ?_
      execute := ?_
      stackReturnCanonical := ?_
      stackReturnExecutable := ?_
      stackReturnOutside := ?_
      outputSeparate := ?_ }
  · change ValidRegion s.rip 385
    rw [ready.pc]
    exact validRegion codeOk
  · change ValidRegion s.regs.rdi 16
    rw [ready.sourceDescriptor]
    exact validRegion srcDescGood
  · change ValidRegion s.regs.rsi 16
    rw [ready.outputDescriptor]
    exact validRegion dstDescGood
  · change ValidRegion (sourceBase s) (sourceSize s)
    rw [ready.sourceAddress, ready.sourceCount]
    exact validRegion srcGood
  · change ValidRegion (outputBase s) (outputSize s)
    rw [ready.outputAddress, ready.outputCount]
    exact validRegion dstGood
  · change ValidRegion s.regs.rsp 8
    rw [ready.stack]
    exact validRegion stackGood
  · change (sourceBase s).toNat + sourceSize s < 2 ^ 64
    rw [ready.sourceAddress, ready.sourceCount]
    exact Nat.lt_of_le_of_lt (Nat.le_trans sourceBound lowInput) (by decide)
  · change (outputBase s).toNat + outputSize s < 2 ^ 64
    rw [ready.outputAddress, ready.outputCount]
    exact Nat.lt_of_le_of_lt (Nat.le_trans outputBound lowOutput) (by decide)
  · change s.regs.rsp.toNat + 8 < 2 ^ 64
    rw [ready.stack]
    omega
  · change s.regs.rdi.toNat % 8 = 0
    rw [ready.sourceDescriptor, localNat entry (by decide : 8 < 112)]
    omega
  · change s.regs.rsi.toNat % 8 = 0
    rw [ready.outputDescriptor, localNat entry (by decide : 24 < 112)]
    omega
  · change s.regs.rsp.toNat % 16 = 8
    rw [ready.stack]
    exact align
  · intro addr lane
    apply entry.readOwned ⟨addr, 1⟩
    rcases lane with a | a | a | a
    · exact ⟨p.scratch, List.mem_append_right _ scratch, fromSrcDesc addr a⟩
    · exact ⟨p.scratch, List.mem_append_right _ scratch, fromDstDesc addr a⟩
    · exact ⟨p.framedBytes, List.mem_append_left _ framed, fromInput addr a⟩
    · exact ⟨p.scratch, List.mem_append_right _ scratch, fromStack addr a⟩
  · intro a written
    exact entry.writeOwned ⟨a, 1⟩ ⟨p.outputBytes, output, fromOutput a written⟩
  · intro a read
    exact entry.readOwned ⟨a, 1⟩ ⟨p.outputBytes, List.mem_append_right _ output, fromOutput a read⟩
  · intro a executed
    exact ⟨p.blockCode, exec, fromCode a executed, entry.mappedCode p.blockCode exec⟩
  · change canonical (callerLink s) = true
    rw [ready.returnWord]
    exact (entry.codeValid wrapper).2 404 (by change 404 < 567; decide)
  · change ∃ code ∈ p.codeRegions, code.contains (callerLink s) 1 ∧ start.grants.execute code
    rw [ready.returnWord]
    exact ⟨p.wrapperCode, wrapper, contin, entry.mappedCode _ wrapper⟩
  · change ¬CodeByte s (callerLink s)
    rw [ready.returnWord]
    exact fun reached => distinctAddresses ((List.pairwise_cons.mp entry.disjointCode).1 _ (by simp [p]))
      contin (fromCode _ reached)
  · intro address written misuse
    have aim := fromOutput _ written
    rcases misuse with h | h | h | h | h
    · exact distinctAddresses (entry.disjointWrites _ output _ (List.mem_append_left _ exec)) aim (fromCode _ h)
    · exact distinctAddresses outputStack aim (fromSrcDesc _ h)
    · exact distinctAddresses outputStack aim (fromDstDesc _ h)
    · exact distinctAddresses (entry.disjointWrites _ output _ (List.mem_append_right _ framed)) aim (fromInput _ h)
    · exact distinctAddresses outputStack aim (fromStack _ h)

theorem runBlock {start : Invocation} (entry : Entry start) {s : Cpu} {src dst : Region}
    (ready : Ready start s src dst) :
    ∃ final steps trace, Snappy.UncompressBlock.X86_64.expected.runs (decoderState start s) final steps trace ∧
      Path start.place.code (trace.map (List.map blockAccess)) s final.cpu ∧
      Snappy.UncompressBlock.X86_64.expected.reference (decoderState start s) final ∧
      Snappy.UncompressBlock.X86_64.callFootprint (decoderState start s) trace ∧
      Snappy.UncompressBlock.X86_64.expected.abi (decoderState start s) final ∧
      final.cpu.rip = start.place.code + 404#64 ∧ CellFrame start final.cpu.mem ∧ steps ≤ 556 * src.size + 13 := by
  let initial := decoderState start s
  have permission := typedEntry entry ready
  obtain ⟨cpu, trace, complete, result⟩ := Snappy.UncompressBlock.X86_64.replay_decode_call permission
  let final : CallState := ⟨cpu, initial.grants⟩
  have actual : Snappy.UncompressBlock.X86_64.expected.runs initial final trace.length trace :=
    ⟨complete, rfl, rfl⟩
  have footprint : Snappy.UncompressBlock.X86_64.callFootprint initial trace := by
    refine ⟨result.reads, ?_⟩
    intro event present access listed lane inside
    have owned := Snappy.UncompressBlock.X86_64.completed_accesses permission complete event present access listed lane inside
    have granted := Snappy.UncompressBlock.X86_64.completed_granted permission complete event present access listed lane inside
    cases kind : access.kind <;> rw [kind] at owned granted <;> exact ⟨owned, granted⟩
  have atBlock := complete.1
  change Snappy.UncompressBlock.X86_64.Traced s.rip trace s cpu at atBlock
  rw [ready.pc] at atBlock
  refine ⟨final, trace.length, trace, actual, linkBlock entry atBlock, result.output, footprint,
    ⟨result.stack, complete.2, result.running, result.registers⟩, ?_, ?_, ?_⟩
  · have exit := complete.2
    change cpu.rip = callerLink s at exit
    rwa [ready.returnWord] at exit
  · intro address outside
    have target : start.place.outputBytes ∈ start.place.mutable := by simp [Placement.mutable]
    have dstValid := validSubregion (entry.mutableValid target) ready.outputWithin
    have notWritten : ¬OutputByte s address := by
      intro touches
      unfold OutputByte at touches
      rw [ready.outputAddress, ready.outputCount] at touches
      exact outside ⟨_, target, containsTrans ready.outputWithin (containedByte dstValid touches)⟩
    exact (result.memory.read_eq _ notWritten).trans (ready.frame address outside)
  · have bound := result.bounded
    change trace.length ≤ 556 * sourceSize s + 13 at bound
    rwa [ready.sourceCount] at bound

end Decoder
end Snappy.FrameUncompress.X86_64
