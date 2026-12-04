import SnappyProofs.GetUncompressedLength.X86_64Complete

namespace Snappy.GetUncompressedLength.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access CallState containsOffset fetchEvent)

private theorem fetchSafe {start : Invocation} (entry : Entry start) {offset width : Nat}
    (fits : offset + width ≤ 60) (positive : 0 < width) :
    permitted start.place ⟨.fetch, start.place.code + BitVec.ofNat 64 offset, width⟩ :=
  Or.inl (containsOffset (entry.valid start.place.wrapperCode (by simp)) fits positive)

private theorem headerSafe {start : Invocation} (entry : Entry start) {offset : Nat} (fits : offset + 8 ≤ 24) :
    permitted start.place ⟨.read, start.place.header.base + BitVec.ofNat 64 offset, 8⟩ :=
  Or.inl (headerWord entry fits)

private theorem stackReadSafe {start : Invocation} (entry : Entry start) {offset : Nat} (fits : offset + 8 ≤ 56) :
    permitted start.place ⟨.read, start.place.stackAt offset, 8⟩ :=
  Or.inr (Or.inr (stackAccess entry (width := 8) fits (by decide)))

private theorem stackWriteSafe {start : Invocation} (entry : Entry start) {offset : Nat} (fits : offset + 8 ≤ 56) :
    permitted start.place ⟨.write, start.place.stackAt offset, 8⟩ :=
  Or.inr (stackAccess entry (width := 8) fits (by decide))

private theorem outputSafe {start : Invocation} (entry : Entry start) :
    permitted start.place ⟨.write, start.place.output.base, 8⟩ := by
  apply Or.inl
  simpa using containsOffset (entry.valid start.place.output (by simp)) (offset := 0) entry.outputSize (by decide)

private theorem prefixWithin {start : Invocation} (entry : Entry start) {row : List Access}
    (member : row ∈ (List.range' 0 11).map (prefixEvents start.place)) :
    ∀ item ∈ row, permitted start.place item := by
  obtain ⟨index, located, rfl⟩ := List.mem_map.mp member
  have small : index < 11 := by have h := List.mem_range'.mp located; omega
  intro item seen
  have cases := prefixCases ⟨index, small⟩
  change index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 ∨
    index = 6 ∨ index = 7 ∨ index = 8 ∨ index = 9 ∨ index = 10 at cases
  rcases cases with k | k | k | k | k | k | k | k | k | k | k <;> subst index <;>
    simp [prefixEvents, prefixOffsets, prefixInstructions] at seen
  · rcases seen with rfl | rfl
    · simpa using fetchSafe entry (offset := 0) (width := 1) (by decide) (by decide)
    · exact stackWriteSafe entry (offset := 40) (by decide)
  · subst item
    exact fetchSafe entry (offset := 1) (by decide) (by decide)
  · subst item
    exact fetchSafe entry (offset := 5) (by decide) (by decide)
  · rcases seen with rfl | rfl
    · exact fetchSafe entry (offset := 8) (by decide) (by decide)
    · exact headerSafe entry (offset := 8) (by decide)
  · subst item
    exact fetchSafe entry (offset := 12) (by decide) (by decide)
  · rcases seen with rfl | rfl
    · exact fetchSafe entry (offset := 15) (by decide) (by decide)
    · exact stackWriteSafe entry (offset := 8) (by decide)
  · rcases seen with rfl | rfl
    · exact fetchSafe entry (offset := 19) (by decide) (by decide)
    · exact headerSafe entry (offset := 16) (by decide)
  · rcases seen with rfl | rfl
    · exact fetchSafe entry (offset := 23) (by decide) (by decide)
    · exact stackWriteSafe entry (offset := 16) (by decide)
  · subst item
    exact fetchSafe entry (offset := 28) (by decide) (by decide)
  · subst item
    exact fetchSafe entry (offset := 31) (by decide) (by decide)
  · rcases seen with rfl | rfl
    · exact fetchSafe entry (offset := 36) (by decide) (by decide)
    · exact stackWriteSafe entry (offset := 0) (by decide)

private theorem exitWithin {start : Invocation} (entry : Entry start) (success : Bool) {row : List Access}
    (member : row ∈ exitEvents start.place success) : ∀ item ∈ row, permitted start.place item := by
  intro item seen
  have shape : row ∈ exitEvents start.place true := by
    cases success
    · simp [exitEvents] at member ⊢
      rcases member with a | b | c | d | e
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl d)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e)))))
    · exact member
  simp [exitEvents] at shape
  rcases shape with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [fetchEvent] at seen
  · subst item
    exact fetchSafe entry (offset := 41) (by decide) (by decide)
  · subst item
    exact fetchSafe entry (offset := 44) (by decide) (by decide)
  · rcases seen with rfl | rfl
    · exact fetchSafe entry (offset := 46) (by decide) (by decide)
    · exact stackReadSafe entry (offset := 24) (by decide)
  · rcases seen with rfl | rfl
    · exact fetchSafe entry (offset := 51) (by decide) (by decide)
    · exact outputSafe entry
  · subst item
    exact fetchSafe entry (offset := 54) (by decide) (by decide)
  · rcases seen with rfl | rfl
    · exact fetchSafe entry (offset := 58) (by decide) (by decide)
    · exact stackReadSafe entry (offset := 40) (by decide)
  · rcases seen with rfl | rfl
    · exact fetchSafe entry (offset := 59) (by decide) (by decide)
    · exact stackReadSafe entry (offset := 48) (by decide)

private theorem calleeWithin {start : Invocation} (entry : Entry start) {access : Access}
    (permit : Snappy.ReadLength.X86_64.permitted (readerStart start).call access) : permitted start.place access := by
  have span := stackAccess entry (offset := 8) (width := 16) (by decide) (by decide)
  have localResult := stackAccess entry (offset := 24) (width := 16) (by decide) (by decide)
  have ret := stackAccess entry (offset := 0) (width := 8) (by decide) (by decide)
  have zero : start.place.stackAt 0 = start.place.stack.base := by simp [Placement.stackAt]
  rw [zero] at ret
  obtain ⟨kind, address, bytes⟩ := access
  cases kind with
  | fetch => exact Or.inr permit
  | read =>
    rcases permit with descriptor | input | saved
    · exact Or.inr (Or.inr (containsTrans span descriptor))
    · exact Or.inr (Or.inl input)
    · exact Or.inr (Or.inr (containsTrans ret saved))
  | write => exact Or.inr (containsTrans localResult permit)

theorem completionFootprint {start : Invocation} {mid : CallState} {steps : Nat} {trace : List (List Access)}
    (entry : Entry start) (known : Completion start mid steps trace) :
    Footprint start (finishInvocation start mid) (totalTrace start trace) := by
  refine ⟨?_, fun address output stack => memoryOutsideStackAndOutput entry known.reference known.abi
    known.callee.2.2.2.1 stack output⟩
  intro row member item part
  unfold totalTrace at member
  rcases List.mem_append.mp member with head | tail
  · rcases List.mem_append.mp head with entryPart | reader
    · exact prefixWithin entry entryPart item part
    · exact calleeWithin entry (known.footprint.1 row reader item part)
  · exact exitWithin entry _ tail item part

end Snappy.GetUncompressedLength.X86_64
