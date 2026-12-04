import SnappyProofs.FrameUncompress.X86_64CompressedOwnership
import SnappyProofs.FrameUncompress.X86_64BlockSetup

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access Region)
open Snappy.GetUncompressedLength.X86_64 (containsTrans validSubregion)

theorem decoderSetupOwned {start : Invocation} (entry : Entry start) (past : List (List Access)) :
    OwnsRows start.place past (Decoder.setupEvents start.place) := by
  unfold Decoder.setupEvents localStoreEvent callEvent
  refine .step (compressedFetchOwned entry (by decide)) ?_
  refine compressedRowOwned entry (by decide) ?_ (compressedRowOwned entry (by decide) ?_ ?_)
  · intro operation occurs
    simp only [List.mem_singleton] at occurs
    subst operation
    exact compressedStackWrite entry (offset := 24) (by decide)
  · intro operation occurs
    simp only [List.mem_singleton] at occurs
    subst operation
    exact compressedStackWrite entry (offset := 32) (by decide)
  · refine .step (compressedFetchOwned entry (by decide)) (.step (compressedFetchOwned entry (by decide)) ?_)
    refine compressedRowOwned entry (by decide) ?_ .empty
    intro operation occurs
    simp only [List.mem_singleton] at occurs
    subst operation
    rw [← BitVec.add_zero start.place.frameStart]
    exact compressedStackWrite entry (offset := 0) (by decide)

theorem decoderReturnOwned {start : Invocation} (entry : Entry start) (past : List (List Access)) :
    OwnsRows start.place past (Decoder.returnEvents start.place) :=
  .step (compressedFetchOwned entry (by decide)) (.step (compressedFetchOwned entry (by decide)) .empty)

namespace CompressedBlockTrace

open Snappy.UncompressBlock.X86_64 (ScopedReads CallState EntryRead ReadAllowed PublicRead HeaderRead CodeByte
  SourceByte SourceHeaderByte OutputHeaderByte StackByte OutputByte Access.writeAddresses writeAddresses
  sourceHeader sourceBase sourceSize outputBase outputSize outputHeader)

private theorem writtenMapped {prior : List (List Access)} {event : List Snappy.UncompressBlock.X86_64.Access}
    {address : Val} (member : address ∈ writeAddresses event) :
    Written (prior ++ [event.map blockAccess]) address := by
  unfold writeAddresses at member
  obtain ⟨store, occurs, written⟩ := List.mem_flatMap.mp member
  unfold Snappy.UncompressBlock.X86_64.Access.writeAddresses at written
  split at written
  · rename_i writes
    obtain ⟨i, inside, addressAt⟩ := List.mem_map.mp written
    exact ⟨_, List.mem_append_right _ (by simp), blockAccess store, List.mem_map.mpr ⟨store, occurs, rfl⟩,
      by simp [blockAccess, writes], ⟨i, List.mem_range.mp inside, addressAt.symm⟩⟩
  · simp at written

private theorem localHeader {start : Invocation} (entry : Entry start) {s : Cpu} {src dst : Region}
    (ready : Decoder.Ready start s src dst) {address : Val} (header : HeaderRead s address) :
    start.place.scratch.contains address 1 := by
  have mutable : start.place.scratch ∈ start.place.mutable := by simp [Placement.mutable]
  rcases header with source | dest | link
  · obtain ⟨i, inside, rfl⟩ := source
    rw [sourceHeader, ready.sourceDescriptor]
    exact laneInRegion (entry.mutableValid mutable) (localOwned entry (offset := 8) (width := 16) (by decide) (by decide)) inside
  · obtain ⟨i, inside, rfl⟩ := dest
    rw [outputHeader, ready.outputDescriptor]
    exact laneInRegion (entry.mutableValid mutable) (localOwned entry (offset := 24) (width := 16) (by decide) (by decide)) inside
  · obtain ⟨i, inside, rfl⟩ := link
    rw [ready.stack]
    have owned := localOwned entry (offset := 0) (width := 8) (by decide) (by decide)
    change start.place.scratch.contains (start.place.frameStart + 0#64) 8 at owned
    rw [BitVec.add_zero] at owned
    exact laneInRegion (entry.mutableValid mutable) owned inside

private theorem seenRead {start : Invocation} (entry : Entry start) {s : Cpu} {src dst : Region}
    (ready : Decoder.Ready start s src dst) {past : List (List Access)}
    (initialized : ∀ a, HeaderRead s a → Written past a) {a : Val}
    (known : PublicRead s a) :
    Within start.place.borrowed a ∨ (⟨start.place.output, 8⟩ : Region).contains a 1 ∨
      (start.place.scratch.contains a 1 ∨ start.place.outputBytes.contains a 1) ∧ Written past a := by
  have historical (header : HeaderRead s a) :
      Within start.place.borrowed a ∨ (⟨start.place.output, 8⟩ : Region).contains a 1 ∨
        (start.place.scratch.contains a 1 ∨ start.place.outputBytes.contains a 1) ∧ Written past a :=
    .inr (.inr ⟨.inl (localHeader entry ready header), initialized a header⟩)
  rcases known with descriptor | descriptor | source | oldLink
  · exact historical (.inl descriptor)
  · exact historical (.inr (.inl descriptor))
  · obtain ⟨i, inside, rfl⟩ := source
    rw [ready.sourceAddress]
    rw [ready.sourceCount] at inside
    have span : start.place.framedBytes ∈ start.place.borrowed := by simp [Placement.borrowed]
    exact .inl ⟨_, span, laneInRegion (entry.borrowedValid span) ready.inputWithin inside⟩
  · exact historical (.inr (.inr oldLink))

private theorem liftScope {start : Invocation} (entry : Entry start) {s : Cpu} {src dst : Region}
    (ready : Decoder.Ready start s src dst) {prior : List Val}
    {trace : List (List Snappy.UncompressBlock.X86_64.Access)}
    (scope : ScopedReads s prior trace) {past : List (List Access)}
    (initialized : ∀ a, HeaderRead s a → Written past a)
    (previous : ∀ a ∈ prior, Written past a)
    (allowed : ∀ event ∈ trace, ∀ operation ∈ event, ∀ i < operation.width,
      let a := operation.address + BitVec.ofNat 64 i
      match operation.kind with
      | .fetch => CodeByte s a
      | .read => PublicRead s a ∨ OutputByte s a
      | .write => OutputByte s a) :
    OwnsRows start.place past (trace.map (List.map blockAccess)) := by
  induction scope generalizing past with
  | done => exact .empty
  | @next prior event rest chronological tail ih =>
    refine .step ?_ (ih (fun a old => (initialized a old).before) ?_ ?_)
    · intro operation member address observed
      obtain ⟨core, listed, rfl⟩ := List.mem_map.mp member
      obtain ⟨i, inside, rfl⟩ := observed
      have allowance := allowed event (.head _) core listed i inside
      rcases core with ⟨kind, base, width⟩
      cases kind <;> simp only [blockAccess]
      case fetch =>
        obtain ⟨site, bound, same⟩ := allowance
        rw [same, ready.pc]
        have code : start.place.blockCode ∈ start.place.codeRegions := by simp [Placement.codeRegions]
        exact ⟨_, code, laneInRegion (entry.codeValid code)
          (show start.place.blockCode.contains (blockBase start.place.code) 385 from ⟨Nat.le_refl _, Nat.le_refl _⟩) bound⟩
      case write =>
        obtain ⟨j, bound, same⟩ := allowance
        rw [same, ready.outputAddress]
        rw [ready.outputCount] at bound
        have output : start.place.outputBytes ∈ start.place.mutable := by simp [Placement.mutable]
        exact ⟨_, output, laneInRegion (entry.mutableValid output) ready.outputWithin bound⟩
      case read =>
        rcases allowance with borrowed | target
        · exact seenRead entry ready initialized borrowed
        · have seen := chronological _ listed rfl i inside
          rcases seen with initial | written
          · exact seenRead entry ready initialized initial.public
          · refine .inr (.inr ⟨.inr ?_, previous _ written.2⟩)
            obtain ⟨j, bound, same⟩ := target
            rw [same, ready.outputAddress]
            rw [ready.outputCount] at bound
            exact laneInRegion (entry.mutableValid (by simp [Placement.mutable])) ready.outputWithin bound
    · intro a present
      rcases List.mem_append.mp present with prior | newly
      · exact (previous a prior).before
      · exact writtenMapped newly
    · intro row member
      exact allowed row (.tail _ member)

theorem decoderLeafOwned {start : Invocation} (entry : Entry start) {s : Cpu} {src dst : Region}
    (ready : Decoder.Ready start s src dst) {trace : List (List Snappy.UncompressBlock.X86_64.Access)}
    (footprint : Snappy.UncompressBlock.X86_64.callFootprint (Decoder.decoderState start s) trace)
    {past : List (List Access)} (initialized : ∀ a, HeaderRead s a → Written past a) :
    OwnsRows start.place past (trace.map (List.map blockAccess)) := by
  apply liftScope entry ready footprint.1 initialized (by simp)
  intro row member access present i inside
  have check := footprint.2 row member access present i inside
  rcases access with ⟨kind, address, width⟩
  cases kind <;> exact check.1

theorem decoderArgumentsWritten {start : Invocation} (entry : Entry start) {s : Cpu} {src dst : Region}
    (ready : Decoder.Ready start s src dst) {past : List (List Access)}
    (sourceWritten : ∀ a, (localSlot start.place 8 16).contains a 1 → Written past a)
    {address : Val} (required : HeaderRead s address) : Written (past ++ Decoder.setupEvents start.place) address := by
  rcases required with source | dest | link
  · obtain ⟨i, within, rfl⟩ := source
    apply Written.before
    apply sourceWritten
    have owned := localOwned entry (offset := 8) (width := 16) (by decide) (by decide)
    have valid := validSubregion (entry.mutableValid (by simp [Placement.mutable])) owned
    rw [sourceHeader, ready.sourceDescriptor]
    exact laneInRegion valid
      (show (localSlot start.place 8 16).contains (start.place.frameStart + 8#64) 16 from
        ⟨Nat.le_refl _, Nat.le_refl _⟩) within
  · obtain ⟨i, within, rfl⟩ := dest
    rw [outputHeader, ready.outputDescriptor]
    apply Written.after
    by_cases first : i < 8
    · refine writtenSameSpan (a := start.place.frameStart + 24#64) (width := 8) (row := localStoreEvent start.place 381 16 5)
        (by simp [Decoder.setupEvents]) (List.mem_append_right _ (by simp)) ?_
      exact ⟨i, first, rfl⟩
    · have second : i - 8 < 8 := by omega
      refine writtenSameSpan (a := start.place.frameStart + 32#64) (width := 8) (row := localStoreEvent start.place 386 24 5)
        (by simp [Decoder.setupEvents]) (List.mem_append_right _ (by simp)) ?_
      refine ⟨i - 8, second, ?_⟩
      have lane : i = 8 + (i - 8) := by omega
      conv => lhs; rw [lane, BitVec.ofNat_add, ← BitVec.add_assoc]
      change start.place.frameStart + 24#64 + 8#64 + BitVec.ofNat 64 (i - 8) =
        start.place.frameStart + 32#64 + BitVec.ofNat 64 (i - 8)
      bv_omega
  · obtain ⟨i, within, rfl⟩ := link
    rw [ready.stack]
    apply Written.after
    exact writtenSameSpan (row := callEvent start.place 399) (by simp [Decoder.setupEvents])
      (List.mem_append_right _ (by simp)) ⟨i, within, rfl⟩

end CompressedBlockTrace
end Snappy.FrameUncompress.X86_64
