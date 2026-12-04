import SnappyProofs.FrameUncompress.X86_64HeaderValue
import SnappyProofs.GetUncompressedLength.X86_64Stack
import SnappyProofs.FrameUncompress.X86_64ReaderCore

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access CallState Region Site callEntry containsOffset distinctAddresses)
open Snappy.GetUncompressedLength.X86_64 (validSubregion disjointSubregions disjointSymm)

def localSlot (p : Placement) (offset width : Nat) : Region :=
  ⟨p.frameStart + BitVec.ofNat 64 offset, width⟩

theorem localOwned {start : Invocation} (entry : Entry start) {offset width : Nat}
    (fits : offset + width ≤ 112) (nonempty : 0 < width) :
    start.place.scratch.contains (localSlot start.place offset width).base width :=
  containsOffset (entry.mutableValid (by simp [Placement.mutable])) fits nonempty

theorem localNat {start : Invocation} (entry : Entry start) {offset : Nat} (inside : offset < 112) :
    (start.place.frameStart + BitVec.ofNat 64 offset).toNat = start.place.frameStart.toNat + offset := by
  have mapped := entry.frameMapped
  exact mappedOffset (r := start.place.scratch) (by change start.place.frameStart.toNat + 112 ≤ 2 ^ 47; omega) inside

theorem localSeparate {start : Invocation} (entry : Entry start) {left right m n : Nat}
    (insideLeft : left < 112) (insideRight : right < 112)
    (order : left + m ≤ right ∨ right + n ≤ left) :
    (localSlot start.place left m).disjoint (localSlot start.place right n) := by
  unfold Region.disjoint localSlot
  dsimp only
  rw [localNat entry insideLeft, localNat entry insideRight]
  rcases order with forward | backward
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

def readerInput (p : Placement) (used : Nat) (bytes : List UInt8) : Region :=
  ⟨p.data + BitVec.ofNat 64 used, bytes.length⟩

def readerState (start : Invocation) (cpu : Cpu) (used : Nat) (bytes : List UInt8) : CallState :=
  ⟨⟨readerBase start.place.code, localSlot start.place 8 16, readerInput start.place used bytes,
      localSlot start.place 24 16, ⟨start.place.frameStart, 8⟩, bytes⟩, start.grants, cpu⟩

structure ReaderReady (start : Invocation) (cpu : Cpu) (used : Nat) (bytes : List UInt8) : Prop where
  working : cpu.ms = none
  direction : cpu.flags.df = false
  mem : CellFrame start cpu.mem
  pc : cpu.rip = readerBase start.place.code
  stack : cpu.regs.rsp = start.place.frameStart
  descriptor : cpu.regs.rdi = start.place.frameStart + 8#64
  result : cpu.regs.rsi = start.place.frameStart + 24#64
  payload : cpu.mem.readSize .q (start.place.frameStart + 8#64) = start.place.data + BitVec.ofNat 64 used
  length : (cpu.mem.readSize .q (start.place.frameStart + 16#64)).toNat = bytes.length
  continuation : cpu.mem.readSize .q start.place.frameStart = start.place.code + 321#64
  inputRange : start.place.framedBytes.contains (start.place.data + BitVec.ofNat 64 used) bytes.length
  copied : ∀ j b, bytes[j]? = some b → cpu.mem.read
    (start.place.data + BitVec.ofNat 64 used + BitVec.ofNat 64 j) = b.toBitVec

set_option maxRecDepth 25000 in
private theorem readerImageBound : ∀ row ∈ Snappy.ReadLength.X86_64.sites, row.offset + row.bytes.length ≤ 79 := by
  decide +kernel

theorem CellFrame.readerImage {start : Invocation} (entry : Entry start) {m : Mem} (memory : CellFrame start m) :
    Snappy.ReadLength.X86_64.ImageLoaded (readerBase start.place.code) m := by
  intro row member
  rw [← entry.reader row member]
  unfold Site.bytesAt
  simp only [List.length_map, List.length_range]
  apply List.map_congr_left
  intro i ranges
  have within : i < row.bytes.length := List.mem_range.mp ranges
  have endAt := readerImageBound row member
  have code : start.place.readerCode ∈ start.place.codeRegions := by simp [Placement.codeRegions]
  have byte := containsOffset (entry.codeValid code) (offset := row.offset + i) (width := 1)
    (by change _ ≤ 79; omega) (by decide)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at byte
  congr 1
  exact memory _ (outsideWrites entry (List.mem_append_left _ code) byte)

theorem readerEntry {start : Invocation} (entry : Entry start) {cpu : Cpu} {used : Nat} {bytes : List UInt8}
    (ready : ReaderReady start cpu used bytes) : callEntry (readerState start cpu used bytes) := by
  have scratch : start.place.scratch ∈ start.place.mutable := by simp [Placement.mutable]
  have source : start.place.framedBytes ∈ start.place.borrowed := by simp [Placement.borrowed]
  have outer : start.place.wrapperCode ∈ start.place.codeRegions := by simp [Placement.codeRegions]
  have inner : start.place.readerCode ∈ start.place.codeRegions := by simp [Placement.codeRegions]
  have stackValid := entry.mutableValid scratch
  have argOwned := localOwned entry (offset := 8) (width := 16) (by decide) (by decide)
  have outOwned := localOwned entry (offset := 24) (width := 16) (by decide) (by decide)
  have retOwned : start.place.scratch.contains start.place.frameStart 8 := by
    have covered := localOwned entry (offset := 0) (width := 8) (by decide) (by decide)
    simpa only [localSlot, BitVec.add_zero] using covered
  have continues := containsOffset (entry.codeValid outer) (offset := 321) (width := 1)
    (by change 321 + 1 ≤ 567; decide) (by decide)
  have stackAligned := entry.stackAligned
  have bounded := entry.frameMapped
  refine
    { codeValid := entry.codeValid inner
      descriptorValid := validSubregion stackValid argOwned
      inputValid := validSubregion (entry.borrowedValid source) ready.inputRange
      outputValid := validSubregion stackValid outOwned
      stackValid := validSubregion stackValid retOwned
      descriptorSize := by change 16 ≤ 16; decide
      inputSize := Nat.le_refl _
      outputSize := by change 16 ≤ 16; decide
      stackSize := by change 8 ≤ 8; decide
      stackTopValid := by change start.place.frameStart.toNat + 8 < 2 ^ 64; omega
      descriptorAlign := ?_
      outputAlign := ?_
      stackAlign := entry.stackAligned
      codeGrant := entry.mappedCode _ inner
      descriptorGrant := entry.readOwned _ ⟨_, List.mem_append_right _ scratch, argOwned⟩
      inputGrant := entry.readOwned _ ⟨_, List.mem_append_left _ source, ready.inputRange⟩
      stackGrant := entry.readOwned _ ⟨_, List.mem_append_right _ scratch, retOwned⟩
      outputGrant := entry.writeOwned _ ⟨_, scratch, outOwned⟩
      separateCode := disjointSubregions outOwned (entry.disjointWrites _ scratch _ (List.mem_append_left _ inner))
      separateDescriptor := localSeparate entry (by decide) (by decide) (by decide)
      separateInput := ?_
      separateStack := ?_
      pc := ready.pc
      running := ready.working
      direction := ready.direction
      image := ready.mem.readerImage entry
      returnCanonical := ?_
      returnOutside := ?_
      descriptorAddress := ready.descriptor
      outputAddress := ready.result
      stackAddress := ready.stack
      inputAddress := ready.payload
      count := ?_
      bytes := ready.copied }
  · change (start.place.frameStart + 8#64).toNat % 8 = 0
    rw [localNat entry (by decide : 8 < 112)]
    omega
  · change (start.place.frameStart + 24#64).toNat % 8 = 0
    rw [localNat entry (by decide : 24 < 112)]
    omega
  · have outside := entry.disjointWrites _ scratch _ (List.mem_append_right _ source)
    have reduce := disjointSubregions outOwned outside
    exact disjointSymm (disjointSubregions ready.inputRange (disjointSymm reduce))
  · have outside := localSeparate entry (left := 24) (right := 0) (m := 16) (n := 8)
      (by decide) (by decide) (by decide)
    change (localSlot start.place 24 16).disjoint ⟨start.place.frameStart, 8⟩
    simpa only [localSlot, BitVec.add_zero] using outside
  · change canonical (cpu.mem.readSize .q start.place.frameStart) = true
    rw [ready.continuation]
    exact (entry.codeValid outer).2 321 (by change 321 < 567; decide)
  · change ¬start.place.readerCode.contains (cpu.mem.readSize .q start.place.frameStart) 1
    rw [ready.continuation]
    exact distinctAddresses ((List.pairwise_cons.mp entry.disjointCode).1 _ (by simp)) continues
  · change (cpu.mem.readSize .q (start.place.frameStart + 8#64 + 8#64)).toNat = _
    rw [BitVec.add_assoc]
    exact ready.length

theorem runReader {start : Invocation} (entry : Entry start) {cpu : Cpu} {used : Nat} {bytes : List UInt8}
    (ready : ReaderReady start cpu used bytes) :
    ∃ final steps trace, Snappy.ReadLength.X86_64.callRuns (readerState start cpu used bytes) final steps trace ∧
      Snappy.ReadLength.X86_64.callReference (readerState start cpu used bytes) final ∧
      Snappy.ReadLength.X86_64.callFootprint (readerState start cpu used bytes) final trace ∧
      Snappy.ReadLength.X86_64.callABI (readerState start cpu used bytes) final ∧
      steps ≤ 89 ∧ Path start.place.code trace cpu final.cpu := by
  let initial := readerState start cpu used bytes
  let final : CallState := ⟨initial.call, initial.grants, Snappy.ReadLength.X86_64.execute initial.call.codeBase cpu⟩
  let trace := Snappy.ReadLength.X86_64.expectedTrace initial
  have admission := readerEntry entry ready
  obtain ⟨execution, reference, abi⟩ := ReaderCore.replayCore admission
  have footprint : Snappy.ReadLength.X86_64.callFootprint initial final trace :=
    ⟨Snappy.ReadLength.X86_64.traceSafe admission, Snappy.ReadLength.X86_64.preservedMemory admission reference⟩
  have count : trace.length ≤ 89 := Snappy.ReadLength.X86_64.invocationEvents_length _ _ _ _ _ _
  exact ⟨final, trace.length, trace, execution, reference, footprint, abi, count,
    linkReader entry execution.2.2.2.2.2⟩

end Snappy.FrameUncompress.X86_64
