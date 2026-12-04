import SnappyProofs.Uncompress.X86_64Ownership
import SnappyProofs.Uncompress.X86_64TraceShape

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access fetchEvent pureEvents containsOffset)
open Snappy.GetUncompressedLength.X86_64 (prefixOffsets)

def StaticTrace (s : Invocation) (trace : List (List Access)) : Prop :=
  ∀ row ∈ trace, ∀ access ∈ row, Owned s [] access

theorem StaticTrace.append {s : Invocation} {a b : List (List Access)}
    (left : StaticTrace s a) (right : StaticTrace s b) : StaticTrace s (a ++ b) := by
  intro row seen
  exact (List.mem_append.mp seen).elim (left row) (right row)

private theorem fetch_owned {s : Invocation} (entry : Entry s) {offset width : Nat}
    (within : offset + width ≤ 143) (positive : 0 < width) :
    Owned s [] ⟨.fetch, s.place.code + BitVec.ofNat 64 offset, width⟩ := by
  intro address located
  exact .inl (byte_in_access entry.layout.wrapperValid (containsOffset entry.layout.wrapperValid within positive) located)

private theorem row_fetch {s : Invocation} (entry : Entry s) {offset width}
    (within : offset + width ≤ 143) (positive : 0 < width) :
    StaticTrace s [fetchEvent s.place.code offset width] := by
  intro row listed access observed
  simp only [List.mem_singleton] at listed
  subst row
  simp only [fetchEvent, List.mem_singleton] at observed
  subst access
  exact fetch_owned entry within positive

theorem own_pure_rows {s : Invocation} (entry : Entry s) {ranges : List (Nat × Nat)}
    (within : ∀ pair ∈ ranges, pair.1 + pair.2 ≤ 143 ∧ 0 < pair.2) :
    StaticTrace s (pureEvents s.place.code ranges) := by
  intro row listed access observed
  obtain ⟨⟨offset, width⟩, member, rfl⟩ := List.mem_map.mp listed
  exact row_fetch entry (within _ member).1 (within _ member).2 _ (List.mem_singleton_self _) _ observed

private theorem read_header {s : Invocation} (entry : Entry s) {offset : Nat} (within : offset + 8 ≤ 24) :
    Owned s [] ⟨.read, s.place.header.base + BitVec.ofNat 64 offset, 8⟩ := by
  intro address inside
  exact .inl (.inl (byte_in_access entry.headerValid (header_contains_word entry within) inside))

private theorem read_scratch {s : Invocation} (entry : Entry s) {offset : Nat} (within : offset + 8 ≤ 48) :
    Owned s [] ⟨.read, s.place.slot offset, 8⟩ := by
  intro address inside
  exact .inr (.inl (byte_in_access (scratch_mapped entry) (scratch_contains entry within (by decide)) inside))

private theorem read_caller_link {s : Invocation} (entry : Entry s) :
    Owned s [] ⟨.read, s.place.slot 48, 8⟩ := by
  intro address inside
  have here : (s.place.word 48).contains (s.place.slot 48) 8 := by
    change (s.place.slot 48).toNat ≤ _ ∧ (s.place.slot 48).toNat + 8 ≤ _
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  exact .inl (.inr (.inr (byte_in_access (saved_link_mapped entry) here inside)))

private theorem read_capacity {s : Invocation} (entry : Entry s) :
    Owned s [] ⟨.read, s.place.output, 8⟩ := by
  intro address inside
  have here : (⟨s.place.output,8⟩ : Snappy.ReadLength.X86_64.Region).contains s.place.output 8 :=
    ⟨Nat.le_refl _, Nat.le_refl _⟩
  exact .inr (.inr (.inl (byte_in_access (capacity_mapped entry) here inside)))

private theorem write_scratch {s : Invocation} (entry : Entry s) {offset : Nat} (within : offset + 8 ≤ 48) :
    Owned s [] ⟨.write, s.place.slot offset, 8⟩ := by
  intro address inside
  exact .inl (byte_in_access (scratch_mapped entry) (scratch_contains entry within (by decide)) inside)

private theorem write_header {s : Invocation} (entry : Entry s) (capacity : 24 ≤ s.place.capacity)
    {offset : Nat} (within : offset + 8 ≤ 24) :
    Owned s [] ⟨.write, s.place.output + BitVec.ofNat 64 offset, 8⟩ := by
  intro address inside
  exact .inr (byte_in_access entry.outputValid (header_word_in_output entry within capacity) inside)

set_option linter.unusedSimpArgs false in
theorem front_owned {s : Invocation} (entry : Entry s) : StaticTrace s (frontTrace s) := by
  unfold frontTrace
  apply StaticTrace.append
  · intro group listed access observed
    obtain ⟨index, located, rfl⟩ := List.mem_map.mp listed
    have small : index < 11 := by have h := List.mem_range'.mp located; omega
    have cases := prefixCases ⟨index, small⟩
    change index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 ∨
      index = 6 ∨ index = 7 ∨ index = 8 ∨ index = 9 ∨ index = 10 at cases
    rcases cases with k | k | k | k | k | k | k | k | k | k | k <;> subst index <;>
      simp [prefixEvents, prefixOffsets, firstInstruction, Snappy.GetUncompressedLength.X86_64.prefixInstructions,
        readerCall] at observed
    · rcases observed with rfl | rfl
      · simpa using fetch_owned entry (offset := 0) (width := 1) (by decide) (by decide)
      · exact write_scratch entry (offset := 40) (by decide)
    · subst access; exact fetch_owned entry (offset := 1) (width := 4) (by decide) (by decide)
    · subst access; exact fetch_owned entry (offset := 5) (width := 3) (by decide) (by decide)
    · rcases observed with rfl | rfl
      · exact fetch_owned entry (offset := 8) (width := 4) (by decide) (by decide)
      · exact read_header entry (offset := 8) (by decide)
    · subst access; exact fetch_owned entry (offset := 12) (width := 3) (by decide) (by decide)
    · rcases observed with rfl | rfl
      · exact fetch_owned entry (offset := 15) (width := 4) (by decide) (by decide)
      · exact write_scratch entry (offset := 8) (by decide)
    · rcases observed with rfl | rfl
      · exact fetch_owned entry (offset := 19) (width := 4) (by decide) (by decide)
      · exact read_header entry (offset := 16) (by decide)
    · rcases observed with rfl | rfl
      · exact fetch_owned entry (offset := 23) (width := 5) (by decide) (by decide)
      · exact write_scratch entry (offset := 16) (by decide)
    · subst access; exact fetch_owned entry (offset := 28) (width := 3) (by decide) (by decide)
    · subst access; exact fetch_owned entry (offset := 31) (width := 5) (by decide) (by decide)
    · rcases observed with rfl | rfl
      · exact fetch_owned entry (offset := 36) (width := 5) (by decide) (by decide)
      · exact write_scratch entry (offset := 0) (by decide)
  · intro group listed access observed
    simp only [List.mem_singleton] at listed
    subst group
    simp only [List.mem_cons, List.not_mem_nil, or_false] at observed
    rcases observed with rfl | rfl
    · exact fetch_owned entry (offset := 36) (width := 5) (by decide) (by decide)
    · simpa [Placement.slot] using write_scratch entry (offset := 0) (by decide)

theorem guard_owned {s : Invocation} (entry : Entry s) : StaticTrace s (guardRows s) := by
  unfold guardRows
  apply StaticTrace.append (own_pure_rows entry (ranges := [(41,3),(44,2)]) (by decide +kernel))
  cases SnappyReference.readLength s.place.bytes
  · simp [StaticTrace]
  · apply StaticTrace.append
    · apply StaticTrace.append _ (own_pure_rows entry (ranges := [(59,4),(63,2)]) (by decide +kernel))
      · intro group listed access observed
        simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
        rcases listed with rfl | rfl | rfl <;> simp [fetchEvent] at observed
        · rcases observed with rfl | rfl
          · exact fetch_owned entry (offset := 46) (width := 5) (by decide) (by decide)
          · exact read_scratch entry (offset := 24) (by decide)
        · rcases observed with rfl | rfl
          · exact fetch_owned entry (offset := 51) (width := 5) (by decide) (by decide)
          · exact read_scratch entry (offset := 32) (by decide)
        · rcases observed with rfl | rfl
          · exact fetch_owned entry (offset := 56) (width := 3) (by decide) (by decide)
          · exact read_capacity entry
    · split
      · simp [StaticTrace]
      · exact own_pure_rows entry (by decide +kernel)

set_option linter.unusedSimpArgs false in
theorem preparation_owned {s : Invocation} (entry : Entry s) : StaticTrace s (preparationRows s) := by
  intro group listed access observed
  simp only [preparationRows, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [fetchEvent] at observed
  · rcases observed with rfl | rfl | rfl
    · exact fetch_owned entry (offset := 70) (width := 4) (by decide) (by decide)
    · exact read_scratch entry (offset := 8) (by decide)
    · exact write_scratch entry (offset := 8) (by decide)
  · rcases observed with rfl | rfl | rfl
    · exact fetch_owned entry (offset := 74) (width := 5) (by decide) (by decide)
    · exact read_scratch entry (offset := 16) (by decide)
    · exact write_scratch entry (offset := 16) (by decide)
  · subst access; exact fetch_owned entry (offset := 79) (width := 4) (by decide) (by decide)
  · rcases observed with rfl | rfl
    · exact fetch_owned entry (offset := 83) (width := 5) (by decide) (by decide)
    · exact write_scratch entry (offset := 24) (by decide)
  · rcases observed with rfl | rfl
    · exact fetch_owned entry (offset := 88) (width := 5) (by decide) (by decide)
    · exact write_scratch entry (offset := 32) (by decide)
  · subst access; exact fetch_owned entry (offset := 93) (width := 3) (by decide) (by decide)
  · subst access; exact fetch_owned entry (offset := 96) (width := 5) (by decide) (by decide)
  · rcases observed with rfl | rfl
    · exact fetch_owned entry (offset := 101) (width := 5) (by decide) (by decide)
    · exact write_scratch entry (offset := 0) (by decide)

theorem restore_owned {s : Invocation} (entry : Entry s) :
    StaticTrace s (restoreTrace s.place.code (s.place.slot 8)) := by
  intro group listed access observed
  simp only [restoreTrace, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at observed
  · subst access; exact fetch_owned entry (offset := 137) (width := 4) (by decide) (by decide)
  · rcases observed with rfl | rfl
    · exact fetch_owned entry (offset := 141) (width := 1) (by decide) (by decide)
    · rw [slot_add s.place 8 32]
      exact read_scratch entry (offset := 40) (by decide)
  · rcases observed with rfl | rfl
    · exact fetch_owned entry (offset := 142) (width := 1) (by decide) (by decide)
    · rw [slot_add s.place 8 40]
      exact read_caller_link entry

theorem refusal_owned {s : Invocation} (entry : Entry s) (status : SnappyReference.Refusal) :
    StaticTrace s (refusalTrace s status) := by
  unfold refusalTrace
  apply StaticTrace.append _ (restore_owned entry)
  split
  · exact row_fetch entry (offset := 132) (width := 5) (by decide) (by decide)
  · simp [StaticTrace]

theorem publication_owned {s : Invocation} (entry : Entry s) (capacity : 24 ≤ s.place.capacity) :
    StaticTrace s (publishTrace s.place.code (s.place.slot 8) s.place.output) := by
  intro group listed access observed
  simp only [publishTrace, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at observed
  · rcases observed with rfl | rfl
    · exact fetch_owned entry (offset := 111) (width := 5) (by decide) (by decide)
    · rw [slot_add s.place 8 24]
      exact read_scratch entry (offset := 32) (by decide)
  · rcases observed with rfl | rfl
    · exact fetch_owned entry (offset := 116) (width := 8) (by decide) (by decide)
    · exact write_header entry capacity (offset := 8) (by decide)
  · rcases observed with rfl | rfl
    · exact fetch_owned entry (offset := 124) (width := 4) (by decide) (by decide)
    · exact write_header entry capacity (offset := 16) (by decide)
  · subst access; exact fetch_owned entry (offset := 128) (width := 2) (by decide) (by decide)
  · subst access; exact fetch_owned entry (offset := 130) (width := 2) (by decide) (by decide)

end Snappy.Uncompress.X86_64
