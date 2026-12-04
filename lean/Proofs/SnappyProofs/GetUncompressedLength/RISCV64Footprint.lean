import SnappyProofs.GetUncompressedLength.RISCV64Complete

noncomputable section

namespace Snappy.GetUncompressedLength.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Access instructionFetch containsOffset)

def accessTrace (p : Placement) (trace : List Event) : Prop :=
  ∀ event ∈ trace, ∀ access ∈ event, permitted p access

private theorem outerFetchOwned {start : Invocation} (entry : Entry start) {offset width : Nat}
    (limit : offset + width ≤ 74) (wide : 2 ≤ width) :
    ∀ a ∈ instructionFetch (start.place.code + BitVec.ofNat 64 offset) width, permitted start.place a := by
  unfold instructionFetch
  split
  · intro a member
    rcases List.mem_singleton.mp member with rfl
    exact Or.inl (containsOffset entry.geometry.outer (width := 4) (by change offset + 4 ≤ 76; omega) (by decide))
  · split
    · intro a member
      rcases List.mem_singleton.mp member with rfl
      exact Or.inl (containsOffset entry.geometry.outer (width := 2) (by change offset + 2 ≤ 76; omega) (by decide))
    · intro a member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact Or.inl (containsOffset entry.geometry.outer (width := 2) (by change offset + 2 ≤ 76; omega) (by decide))
      · have inside := containsOffset entry.geometry.outer (offset := offset + 2) (width := 2)
          (by change offset + 2 + 2 ≤ 76; omega) (by decide)
        exact Or.inl (by simpa only [CodeRegion, Placement.wrapperCode, BitVec.ofNat_add, ← BitVec.add_assoc] using inside)

private theorem siteOwned {start : Invocation} (entry : Entry start) {offset width : Nat}
    (limit : offset + width ≤ 74) (wide : 2 ≤ width) {data : List Access}
    (safe : ∀ a ∈ data, permitted start.place a) :
    ∀ a ∈ Snappy.ReadLength.RISCV64.site start.place.code offset width data, permitted start.place a := by
  intro a member
  rcases List.mem_append.mp member with fetch | payload
  · exact outerFetchOwned entry limit wide a fetch
  · exact safe a payload

private theorem oneAccess {p : Placement} {a : Access} (owned : permitted p a) :
    ∀ b ∈ [a], permitted p b := by
  intro b member
  rw [List.mem_singleton.mp member]
  exact owned

theorem accessTrace.append {p : Placement} {head tail : List Event}
    (first : accessTrace p head) (last : accessTrace p tail) :
    accessTrace p (head ++ tail) := by
  intro e member a owned
  rcases List.mem_append.mp member with inside | inside
  · exact first e inside a owned
  · exact last e inside a owned

theorem setupOwned {start : Invocation} (entry : Entry start) : accessTrace start.place (beforeReaderTrace start.place) := by
  apply accessTrace.append
  · intro event member
    simp only [List.mem_cons] at member
    rcases member with rfl | saved
    · exact siteOwned entry (by decide) (by decide) (by simp)
    · obtain ⟨index, small, rfl⟩ := List.mem_map.mp saved
      have limit := List.mem_range.mp small
      exact siteOwned entry (by omega) (by decide)
        (oneAccess (Or.inl (stackWithin entry (offset := 8 * index) (width := 8) (by omega) (by decide))))
  · intro event member
    simp only [setupTrace, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact siteOwned entry (by decide) (by decide) (by simp)
    · exact siteOwned entry (by decide) (by decide) (oneAccess (Or.inl (headerWord entry 8 (by decide))))
    · exact siteOwned entry (by decide) (by decide) (by simp)
    · exact siteOwned entry (by decide) (by decide) (oneAccess (Or.inl (stackWithin entry (offset := 80) (width := 8) (by decide) (by decide))))
    · exact siteOwned entry (by decide) (by decide) (oneAccess (Or.inl (headerWord entry 16 (by decide))))
    · exact siteOwned entry (by decide) (by decide) (oneAccess (Or.inl (stackWithin entry (offset := 88) (width := 8) (by decide) (by decide))))
    · exact siteOwned entry (by decide) (by decide) (by simp)
    · exact siteOwned entry (by decide) (by decide) (by simp)
    · exact siteOwned entry (by decide) (by decide) (by simp)

theorem readerOwned {start : Invocation} (entry : Entry start) {ready after : Cursor start} {steps trace}
    (returned : ReaderReturned start ready after steps trace) : accessTrace start.place trace := by
  intro event member a inside
  have owned := returned.footprint.1 event member a inside
  let span := stackWithin entry (offset := 80) (width := 16) (by decide) (by decide)
  let result := stackWithin entry (offset := 96) (width := 16) (by decide) (by decide)
  cases kind : a.kind <;> simp only [Snappy.GetUncompressedLength.RISCV64.permitted, kind]
  case fetch =>
    rw [Snappy.ReadLength.RISCV64.permitted, kind] at owned
    change start.place.readerCode.contains a.address a.size at owned
    exact Or.inr owned
  case read =>
    rw [Snappy.ReadLength.RISCV64.permitted, kind] at owned
    rcases owned with descriptor | input
    · exact Or.inr (Or.inr (containsSubregion span descriptor))
    · exact Or.inr (Or.inl input)
  case write =>
    rw [Snappy.ReadLength.RISCV64.permitted, kind] at owned
    exact Or.inl (containsSubregion result owned)

theorem publishOwned {start : Invocation} (entry : Entry start) (success : Bool) :
    accessTrace start.place (publishTrace start.place success) := by
  cases success <;> intro event member
  · have justTest := List.mem_singleton.mp member
    subst event
    exact siteOwned entry (by decide) (by decide) (by simp)
  · simp only [publishTrace, ite_true, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact siteOwned entry (by decide) (by decide) (by simp)
    · exact siteOwned entry (by decide) (by decide)
        (oneAccess (Or.inr (Or.inr (stackWithin entry (offset := 96) (width := 8) (by decide) (by decide)))))
    · exact siteOwned entry (by decide) (by decide) (oneAccess (Or.inr (outputWordOwned start.place)))

theorem returnOwned {start : Invocation} (entry : Entry start) : accessTrace start.place (returnTrace start.place) := by
  apply accessTrace.append
  · intro event member
    obtain ⟨index, small, rfl⟩ := List.mem_map.mp member
    have limit := List.mem_range.mp small
    exact siteOwned entry (by omega) (by decide)
      (oneAccess (Or.inr (Or.inr (stackWithin entry (offset := 8 * index) (width := 8) (by omega) (by decide)))))
  · intro event member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> exact siteOwned entry (by decide) (by decide) (by simp)

theorem traceNonconflict {start : Invocation} (entry : Entry start) {trace : List Event}
    (owned : accessTrace start.place trace) :
    ∀ access ∈ trace.flatten, ∀ other, PermittedConcurrentAccess start.place other →
      ¬Snappy.ReadLength.RISCV64.conflicts access other := by
  intro access listed other concurrent conflict
  obtain ⟨event, member, item⟩ := List.mem_flatten.mp listed
  have permitted := owned event member access item
  obtain ⟨i, iSmall, j, jSmall, same, writes⟩ := conflict
  have allowed := concurrent j jSmall
  rw [← same] at allowed
  cases kind : access.kind with
  | fetch =>
    have write : other.kind = .write := by
      rcases writes with bad | write
      · rw [kind] at bad; cases bad
      · exact write
    have protection := allowed.2.2 write
    have own : start.place.wrapperCode.contains access.address access.size ∨
        start.place.readerCode.contains access.address access.size := by
      simpa only [Snappy.GetUncompressedLength.RISCV64.permitted, kind] using permitted
    rcases own with outer | inner
    · exact protection.1 (containedAt entry.geometry.outer outer iSmall).2
    · exact protection.2.1 (containedAt entry.geometry.inner inner iSmall).2
  | read =>
    have write : other.kind = .write := by
      rcases writes with bad | write
      · rw [kind] at bad; cases bad
      · exact write
    have protection := allowed.2.2 write
    have own : PermittedRead start.place access.address access.size := by
      simpa only [Snappy.GetUncompressedLength.RISCV64.permitted, kind] using permitted
    rcases own with header | input | frame
    · exact protection.2.2.1 (containedAt (entry.valid _ (by simp)) header iSmall).2
    · exact protection.2.2.2 (containedAt (entry.valid _ (by simp)) input iSmall).2
    · exact allowed.1 (containedAt (entry.valid _ (by simp)) frame iSmall).2
  | write =>
    have own : PermittedWrite start.place access.address access.size := by
      simpa only [Snappy.GetUncompressedLength.RISCV64.permitted, kind] using permitted
    rcases own with frame | output
    · exact allowed.1 (containedAt (entry.valid _ (by simp)) frame iSmall).2
    · exact allowed.2.1 (containedAt (entry.valid _ (by simp)) (outputWordInside entry output) iSmall).2

theorem completeFootprint {start : Invocation} (entry : Entry start) {ready decoded final : Cursor start} {steps trace}
    (finished : Completed start ready decoded final steps trace) :
    Footprint start (finalInvocation start final) (fullTrace start trace) :=
  ⟨(((setupOwned entry).append (readerOwned entry finished.reader)).append (publishOwned entry _)).append
    (returnOwned entry), final.raw⟩

end Snappy.GetUncompressedLength.RISCV64
