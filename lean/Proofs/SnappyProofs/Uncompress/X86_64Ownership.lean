import SnappyProofs.Uncompress.X86_64Expected
import SnappyProofs.Uncompress.X86_64DecoderEntry

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access Region containsOffset)
open Snappy.GetUncompressedLength.X86_64 (validSubregion containsTrans)

theorem byte_in_access {r : Region} (valid : r.valid) {access : Access}
    (contained : r.contains access.address access.width) {address : Val} (byte : AccessByte access address) :
    r.contains address 1 := by
  obtain ⟨i, fits, rfl⟩ := byte
  have sub := validSubregion (inner := ⟨access.address, access.width⟩) valid contained
  exact containsTrans contained (containsOffset sub (offset := i) (width := 1) (by change i + 1 ≤ access.width; omega) (by decide))

theorem scratch_contains {s : Invocation} (entry : Entry s) {offset width : Nat}
    (fit : offset + width ≤ 48) (positive : 0 < width) :
    s.place.scratch.contains (s.place.slot offset) width := by
  have inStack := stack_access entry (offset := offset) (width := width) (by omega) positive
  obtain ⟨low, _⟩ := inStack
  refine ⟨low, ?_⟩
  have position := stack_nat entry (offset := offset) (by omega)
  change (s.place.slot offset).toNat + width ≤ s.place.frame.toNat + 48
  rw [position]
  omega

theorem scratch_mapped {s : Invocation} (entry : Entry s) : s.place.scratch.valid := by
  apply validSubregion (inner := s.place.scratch) entry.stackValid
  change s.place.frame.toNat ≤ s.place.frame.toNat ∧ s.place.frame.toNat + 48 ≤ s.place.frame.toNat + 56
  omega

theorem saved_link_mapped {s : Invocation} (entry : Entry s) : (s.place.word 48).valid :=
  validSubregion (inner := s.place.word 48) entry.stackValid (stack_access entry (offset := 48) (width := 8) (by decide) (by decide))

theorem capacity_mapped {s : Invocation} (entry : Entry s) : (⟨s.place.output,8⟩ : Region).valid := by
  apply validSubregion (inner := ⟨s.place.output,8⟩) entry.outputValid
  change s.place.output.toNat ≤ s.place.output.toNat ∧
    s.place.output.toNat + 8 ≤ s.place.output.toNat + max 8 s.place.capacity
  omega

theorem capacity_subset {s : Invocation} {address : Val}
    (inside : (⟨s.place.output, 8⟩ : Region).contains address 1) :
    s.place.outputRegion.contains address 1 := by
  change s.place.output.toNat ≤ address.toNat ∧ address.toNat + 1 ≤ s.place.output.toNat + 8 at inside
  change s.place.output.toNat ≤ address.toNat ∧ address.toNat + 1 ≤ s.place.output.toNat + max 8 s.place.capacity
  omega

theorem owned_foreign {s : Invocation} {trace : List (List Access)} {operation : Access}
    (owns : Owned s trace operation) : ForeignDisjoint s operation := by
  intro address byte other external allowed
  obtain ⟨outside, writeOutside⟩ := allowed address external
  have ownedHere := owns address byte
  cases kind : operation.kind <;> simp only [kind] at ownedHere
  · exact ⟨by decide, fun write => writeOutside write (.inl ownedHere)⟩
  · refine ⟨by decide, ?_⟩
    intro write
    rcases ownedHere with readonly | scratch | cap | piece
    · exact writeOutside write (.inr readonly)
    · exact outside (.inl scratch)
    · exact outside (.inr (capacity_subset cap))
    · exact outside (.inr piece.1)
  · exact False.elim (outside ownedHere)

theorem owned_mono {s : Invocation} {previous enlarged : List (List Access)} {access : Access}
    (holds : Owned s previous access) (inside : ∀ row ∈ previous, row ∈ enlarged) :
    Owned s enlarged access := by
  intro address byte
  have authority := holds address byte
  cases kind : access.kind <;> simp only [kind] at authority
  · exact authority
  · rcases authority with read | scratch | cap | feedback
    · exact .inl read
    · exact .inr (.inl scratch)
    · exact .inr (.inr (.inl cap))
    · obtain ⟨out, line, listed, write, member, tag, footprint⟩ := feedback
      exact .inr (.inr (.inr ⟨out, line, inside _ listed, write, member, tag, footprint⟩))
  · exact authority

inductive Authorized (s : Invocation) : List (List Access) → List (List Access) → Prop where
  | nil (previous : List (List Access)) : Authorized s previous []
  | cons {previous rest : List (List Access)} {group : List Access}
      (granted : ∀ access ∈ group, Owned s previous access)
      (following : Authorized s (previous ++ [group]) rest) : Authorized s previous (group :: rest)

theorem Authorized.append {s : Invocation} {start head tail : List (List Access)}
    (a : Authorized s start head) (b : Authorized s (start ++ head) tail) :
    Authorized s start (head ++ tail) := by
  induction a with
  | nil => simpa using b
  | @cons previous remaining group grant rest ih =>
    exact .cons grant (ih (by simpa [List.append_assoc] using b))

theorem Authorized.prepend {s : Invocation} {prev trace : List (List Access)}
    (proof : Authorized s prev trace) (earlier : List (List Access)) : Authorized s (earlier ++ prev) trace := by
  induction proof with
  | nil => exact .nil _
  | @cons previous rest group granted following ih =>
    exact .cons (fun access member => owned_mono (granted access member) fun row h => List.mem_append.mpr (.inr h))
      (by simpa [List.append_assoc] using ih)

theorem Authorized.at {s : Invocation} {prev trace : List (List Access)}
    (proof : Authorized s prev trace) {first rest : List (List Access)} {group : List Access}
    (split : trace = first ++ group :: rest) :
    ∀ access ∈ group, Owned s (prev ++ first) access := by
  induction first generalizing prev trace with
  | nil =>
    subst trace
    cases proof with
    | cons authorized _ => simpa using authorized
  | cons head previous ih =>
    subst trace
    cases proof with
    | cons _ following =>
      simpa [List.append_assoc] using ih following rfl

theorem static_authorized {s : Invocation} {trace : List (List Access)}
    (static : ∀ group ∈ trace, ∀ access ∈ group, Owned s [] access) (prev : List (List Access)) :
    Authorized s prev trace := by
  induction trace generalizing prev with
  | nil => exact .nil _
  | cons group rest ih =>
    exact .cons (fun access present => owned_mono (static group List.mem_cons_self access present) (by simp))
      (ih (fun row member => static row (List.mem_cons_of_mem _ member)) _)

end Snappy.Uncompress.X86_64
