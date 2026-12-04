import SnappyProofs.Uncompress.X86_64WrapperOwnership

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access CallState Region containsOffset)
open Snappy.GetUncompressedLength.X86_64 (containsTrans)
open Snappy.UncompressBlock.X86_64 (ScopedReads OutputByte PublicRead CodeByte)

theorem reader_owned {s : Invocation} {r : CallState} {n : Nat} {trace : List (List Access)}
    (entry : Entry s) (read : ReadTransition s r n trace) : StaticTrace s trace := by
  intro group reported access included address lane
  have grant := read.footprint.1 group reported access included
  unfold Snappy.ReadLength.X86_64.permitted at grant
  cases kind : access.kind with
  | fetch =>
    simp only [kind] at grant
    change s.place.readerCode.contains access.address access.width at grant
    exact .inr (.inl (byte_in_access entry.layout.readerValid grant lane))
  | read =>
    simp only [kind] at grant
    change (s.place.span 8).contains access.address access.width ∨
      s.place.input.contains access.address access.width ∨
      (⟨s.place.frame,8⟩ : Region).contains access.address access.width at grant
    rcases grant with span | source | caller
    · exact .inr (.inl (byte_in_access (scratch_mapped entry)
        (containsTrans (scratch_contains entry (offset := 8) (width := 16) (by decide) (by decide)) span) lane))
    · exact .inl (.inr (.inl (byte_in_access entry.inputValid source lane)))
    · have frame := scratch_contains entry (offset := 0) (width := 8) (by decide) (by decide)
      have same : s.place.slot 0 = s.place.frame := by simp [Placement.slot]
      rw [same] at frame
      exact .inr (.inl (byte_in_access (scratch_mapped entry) (containsTrans frame caller) lane))
  | write =>
    simp only [kind] at grant
    change (s.place.span 24).contains access.address access.width at grant
    exact .inl (byte_in_access (scratch_mapped entry)
      (containsTrans (scratch_contains entry (offset := 24) (width := 16) (by decide) (by decide)) grant) lane)

private def converted (value : Snappy.UncompressBlock.X86_64.Access) : Access :=
  ⟨match value.kind with
    | .fetch => .fetch
    | .read => .read
    | .write => .write, value.address, value.width⟩

private theorem real_output_write {trace : List (List Snappy.UncompressBlock.X86_64.Access)}
    {address : Val} (visited : address ∈ Snappy.UncompressBlock.X86_64.allWrites trace) :
    ∃ row ∈ decoderEvents trace, ∃ write ∈ row, write.kind = .write ∧ AccessByte write address := by
  unfold Snappy.UncompressBlock.X86_64.allWrites at visited
  obtain ⟨event, inTrace, contains⟩ := List.mem_flatMap.mp visited
  obtain ⟨access, inEvent, occurs⟩ := List.mem_flatMap.mp contains
  have writes : access.kind = .write := by
    unfold Snappy.UncompressBlock.X86_64.Access.writeAddresses at occurs
    split at occurs
    · assumption
    · cases occurs
  unfold Snappy.UncompressBlock.X86_64.Access.writeAddresses at occurs
  rw [ite_eq_left writes] at occurs
  obtain ⟨lane, fit, addressEq⟩ := List.mem_map.mp occurs
  refine ⟨event.map converted, List.mem_map.mpr ⟨event, inTrace, rfl⟩,
    converted access, List.mem_map.mpr ⟨access, inEvent, rfl⟩, ?_, ?_⟩
  · simp [converted, writes]
  · exact ⟨lane, List.mem_range.mp fit, addressEq.symm⟩

set_option maxHeartbeats 3400000 in
theorem decoder_owned {s : Invocation} {reader : CallState} {before : Cpu} {n used steps : Nat}
    {after : Snappy.UncompressBlock.X86_64.CallState} {trace}
    (entry : Entry s) (ready : GuardReady s reader before n used)
    (layout : DecoderLayout s before n used)
    (parsed : SnappyReference.readLength s.place.bytes = some (n, used))
    (execution : DecodeTransition (decoderState s (decoderPreparation before)) after steps trace) :
    Authorized s [] (decoderEvents trace) := by
  let cpu := decoderPreparation before
  have consumed := (Snappy.ReadLength.reference_result_invariants parsed).2.2.2
  have wholeInput := source_slice_inside entry (by rw [← entry.inputSize]; exact consumed)
  have wholeOutput := output_slice_inside entry ready.capacity
  have borrowedInput : ∀ address, Snappy.UncompressBlock.X86_64.SourceByte cpu address → s.place.input.contains address 1 := by
    intro address ⟨lane, fits, whereAt⟩
    rw [layout.inputBase] at whereAt
    rw [layout.inputSize, entry.inputSize] at fits
    have slice := Snappy.GetUncompressedLength.X86_64.validSubregion entry.inputValid wholeInput
    have within := containsOffset slice (offset := lane) (width := 1)
      (by change lane + 1 ≤ s.place.input.size - used; omega) (by decide)
    exact containsTrans wholeInput (whereAt.symm ▸ within)
  have borrowedStack : ∀ address, PublicRead cpu address →
      s.place.input.contains address 1 ∨ s.place.scratch.contains address 1 := by
    intro address owned
    rcases owned with span | dest | source | link
    · obtain ⟨lane, fits, whereAt⟩ := span
      rw [layout.inputDescriptor, slot_add] at whereAt
      exact .inr (whereAt.symm ▸ scratch_contains entry (offset := 8+lane) (width := 1) (by omega) (by decide))
    · obtain ⟨lane, fits, whereAt⟩ := dest
      rw [layout.outputDescriptor, slot_add] at whereAt
      exact .inr (whereAt.symm ▸ scratch_contains entry (offset := 24+lane) (width := 1) (by omega) (by decide))
    · exact .inl (borrowedInput _ source)
    · obtain ⟨lane, fits, whereAt⟩ := link
      rw [layout.stack] at whereAt
      exact .inr (whereAt.symm ▸ scratch_contains entry (offset := lane) (width := 1) (by omega) (by decide))
  have policy := execution.footprint.2
  have readHistory := execution.footprint.1
  have authorize (previous later : List (List Snappy.UncompressBlock.X86_64.Access))
      (valid : ScopedReads cpu (Snappy.UncompressBlock.X86_64.allWrites previous) later)
      (granted : ∀ row ∈ later, ∀ access ∈ row, ∀ lane < access.width,
        match access.kind with
        | .fetch => CodeByte cpu (access.address + BitVec.ofNat 64 lane)
        | .read => PublicRead cpu (access.address + BitVec.ofNat 64 lane) ∨ OutputByte cpu (access.address + BitVec.ofNat 64 lane)
        | .write => OutputByte cpu (access.address + BitVec.ofNat 64 lane)) :
      Authorized s (decoderEvents previous) (decoderEvents later) := by
    have aux (prior : List Val) (later : List (List Snappy.UncompressBlock.X86_64.Access))
        (valid : ScopedReads cpu prior later) :
        ∀ previous, prior = Snappy.UncompressBlock.X86_64.allWrites previous →
          (∀ row ∈ later, ∀ access ∈ row, ∀ lane < access.width,
            match access.kind with
            | .fetch => CodeByte cpu (access.address + BitVec.ofNat 64 lane)
            | .read => PublicRead cpu (access.address + BitVec.ofNat 64 lane) ∨ OutputByte cpu (access.address + BitVec.ofNat 64 lane)
            | .write => OutputByte cpu (access.address + BitVec.ofNat 64 lane)) →
          Authorized s (decoderEvents previous) (decoderEvents later) := by
      induction valid with
      | done => intro previous _ _; exact .nil _
      | @next prior event rest allowed _ ih =>
        intro previous priorEq allowedBytes
        change Authorized s (decoderEvents previous) (event.map converted :: decoderEvents rest)
        refine .cons ?_ ?_
        · intro access inRow address inAccess
          obtain ⟨original, member, rfl⟩ := List.mem_map.mp inRow
          obtain ⟨lane, fits, addressEq⟩ := inAccess
          change address = original.address + BitVec.ofNat 64 lane at addressEq
          subst address
          have h := allowedBytes event List.mem_cons_self original member lane fits
          cases kind : original.kind <;> simp only [converted, kind] at h ⊢
          · obtain ⟨offset, within, geometry⟩ := h
            rw [layout.pc] at geometry
            exact .inr (.inr (geometry.symm ▸ containsOffset entry.layout.decoderValid
              (offset := offset) (width := 1) (by change offset + 1 ≤ 385; omega) (by decide)))
          · rcases allowed original member kind lane fits with borrowed | written
            · rcases borrowedStack _ borrowed.public with input | stack
              · exact .inl (.inr (.inl input))
              · exact .inr (.inl stack)
            · rcases h with borrowed | output
              · rcases borrowedStack _ borrowed with input | stack
                · exact .inl (.inr (.inl input))
                · exact .inr (.inl stack)
              · have history := real_output_write (priorEq ▸ written.2)
                exact .inr (.inr (.inr ⟨containsTrans wholeOutput
                  (decoder_output_contains entry ready layout output), history⟩))
          · exact .inr (containsTrans wholeOutput (decoder_output_contains entry ready layout h))
        · have prior' : prior ++ Snappy.UncompressBlock.X86_64.writeAddresses event =
              Snappy.UncompressBlock.X86_64.allWrites (previous ++ [event]) := by
            rw [priorEq]
            simp [Snappy.UncompressBlock.X86_64.allWrites]
          have tail := ih (previous ++ [event]) prior'
            (fun row listed => allowedBytes row (List.mem_cons_of_mem _ listed))
          have shuffle : decoderEvents (previous ++ [event]) = decoderEvents previous ++ [event.map converted] := by
            simp only [decoderEvents, List.map_append, List.map_cons, List.map_nil]
            rfl
          rw [shuffle] at tail
          exact tail
    exact aux _ later valid previous rfl granted
  have runBytes : ∀ row ∈ trace, ∀ access ∈ row, ∀ lane < access.width,
      match access.kind with
      | .fetch => CodeByte cpu (access.address + BitVec.ofNat 64 lane)
      | .read => PublicRead cpu (access.address + BitVec.ofNat 64 lane) ∨ OutputByte cpu (access.address + BitVec.ofNat 64 lane)
      | .write => OutputByte cpu (access.address + BitVec.ofNat 64 lane) := by
    intro row listed access present lane fits
    have h := policy row listed access present lane fits
    cases kind : access.kind <;> simp only [kind] at h ⊢ <;> exact h.1
  exact authorize [] trace readHistory runBytes

end Snappy.Uncompress.X86_64
