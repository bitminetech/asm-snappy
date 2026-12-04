import SnappyProofs.Uncompress.RISCV64Pack
import SnappyProofs.Uncompress.RISCV64Expected
import SnappyProofs.Uncompress.RISCV64Published
import SnappyProofs.UncompressBlock.RISCV64Ownership

noncomputable section

namespace Snappy.Uncompress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Access Event Region instructionFetch containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat containsSubregion containedAt)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)

def StaticGrant (p : Placement) (a : Access) : Prop :=
  match a.kind with
  | .read => DirectRead p a.address a.size
  | _ => Granted p a

def StaticWithin (p : Placement) (trace : List Event) : Prop :=
  ∀ event ∈ trace, ∀ operation ∈ event, StaticGrant p operation

theorem StaticWithin.append {p : Placement} {xs ys : List Event} (left : StaticWithin p xs)
    (right : StaticWithin p ys) : StaticWithin p (xs ++ ys) := by
  intro e eid a aid
  exact (List.mem_append.mp eid).elim (fun h => left e h a aid) (fun h => right e h a aid)

private theorem capacityRegionValid {start : Invocation} (entry : Entry start) : start.place.outputCapacity.valid := by
  have maximum := Nat.le_max_right start.place.capacity 8
  have fit := entry.outputValid
  unfold Region.valid at fit ⊢
  change start.place.output.toNat + max start.place.capacity 8 ≤ 2 ^ 64 at fit
  change start.place.output.toNat + 8 ≤ 2 ^ 64
  omega

theorem StaticWithin.grants {start : Invocation} {trace : List Event} (_entry : Entry start)
    (allowed : StaticWithin start.place trace) : Within start.place trace := by
  intro e member op access
  have owned := allowed e member op access
  cases kind : op.kind
  · simpa only [StaticGrant, kind] using owned
  · rw [StaticGrant, kind] at owned
    rw [Granted, kind]
    rcases owned with header | input | stack | capacity
    · exact .inl header
    · exact .inr (.inl input)
    · exact .inr (.inr (.inl stack))
    · have maxRoom := Nat.le_max_right start.place.capacity 8
      have space : start.place.outputRegion.contains start.place.outputCapacity.base start.place.outputCapacity.size :=
        ⟨Nat.le_refl _, Nat.add_le_add_left maxRoom _⟩
      exact .inr (.inr (.inr (containsSubregion space capacity)))
  · simpa only [StaticGrant, kind] using owned

theorem StaticWithin.owns {start : Invocation} {trace past : List Event} (entry : Entry start)
    (allowed : StaticWithin start.place trace) : OwnsEvents (BorrowedByte start.place) past trace := by
  apply OwnsEvents.noWritesNeeded
  intro e member op access reads i inside
  have owned := allowed e member op access
  rw [StaticGrant, reads] at owned
  rcases owned with header | input | stack | cap
  · exact .inl (containedAt entry.headerValid header inside).2
  · exact .inr (.inl (containedAt entry.inputValid input inside).2)
  · exact .inr (.inr (.inl (containedAt entry.stackValid stack inside).2))
  · exact .inr (.inr (.inr (containedAt (capacityRegionValid entry) cap inside).2))

theorem Within.append {p : Placement} {xs ys : List Event} (left : Within p xs) (right : Within p ys) :
    Within p (xs ++ ys) := by
  intro e eid a aid
  exact (List.mem_append.mp eid).elim (fun h => left e h a aid) (fun h => right e h a aid)

theorem siteGranted {start : Invocation} (entry : Entry start) {offset width : Nat}
    (fits : offset + 4 ≤ 140 ∨ offset = 138 ∧ width = 2) {data : Event}
    (owned : ∀ a ∈ data, StaticGrant start.place a) :
    ∀ a ∈ Snappy.ReadLength.RISCV64.site start.place.code offset width data, StaticGrant start.place a := by
  intro a member
  rcases List.mem_append.mp member with fetch | side
  · unfold instructionFetch at fetch
    split at fetch
    next aligned =>
      have room : offset + 4 ≤ 140 := by
        rcases fits with ordinary | ⟨last, _⟩
        · exact ordinary
        · subst offset
          have address := byteOffsetNat entry.geometry.wrapper (offset := 138) (by change 138 < 140; decide)
          change (start.place.code + 138#64).toNat = start.place.code.toNat + 138 at address
          rw [address] at aligned
          have base := entry.codeAlign
          omega
      rcases List.mem_singleton.mp fetch with rfl
      exact .inl (containsOffset entry.geometry.wrapper (width := 4) room (by decide))
    next _ =>
      have room2 : offset + 2 ≤ 140 := by omega
      split at fetch
      · rcases List.mem_singleton.mp fetch with rfl
        exact .inl (containsOffset entry.geometry.wrapper (width := 2) room2 (by decide))
      next wide =>
        have room : offset + 4 ≤ 140 := by
          rcases fits with ordinary | ⟨_, size⟩
          · exact ordinary
          · exact False.elim (wide size)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at fetch
        rcases fetch with rfl | rfl
        · exact .inl (containsOffset entry.geometry.wrapper (width := 2) room2 (by decide))
        · have second := containsOffset entry.geometry.wrapper (offset := offset + 2) (width := 2)
            (by change offset + 2 + 2 ≤ 140; omega) (by decide)
          rw [BitVec.ofNat_add, ← BitVec.add_assoc] at second
          exact .inl second
  · exact owned a side

private theorem oneData {p : Placement} {access : Access} (owned : StaticGrant p access) :
    ∀ a ∈ [access], StaticGrant p a := by
  intro a event
  rw [List.mem_singleton.mp event]
  exact owned

theorem setupStaticWithin {s : Invocation} (entry : Entry s) : StaticWithin s.place (beforeReaderTrace s.place) := by
  apply StaticWithin.append
  · intro event member
    rcases List.mem_cons.mp member with rfl | saved
    · exact siteGranted entry (by decide) (by simp)
    · obtain ⟨i, inRange, rfl⟩ := List.mem_map.mp saved
      have bound := List.mem_range.mp inRange
      exact siteGranted entry (.inl (by change 2 * (i + 1) + 4 ≤ 140; omega))
        (oneData (.inl (stackWithin entry (offset := 8 * i) (width := 8) (by omega) (by decide))))
  · intro event member
    simp only [setupTrace, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact siteGranted entry (by decide) (by simp)
    · exact siteGranted entry (by decide) (oneData (.inl (headerWord entry 8 (by decide))))
    · exact siteGranted entry (by decide) (by simp)
    · exact siteGranted entry (by decide) (oneData (.inl (stackWithin entry (width := 8) (by decide) (by decide))))
    · exact siteGranted entry (by decide) (oneData (.inl (headerWord entry 16 (by decide))))
    · exact siteGranted entry (by decide) (oneData (.inl (stackWithin entry (width := 8) (by decide) (by decide))))
    · exact siteGranted entry (by decide) (by simp)
    · exact siteGranted entry (by decide) (by simp)
    · exact siteGranted entry (by decide) (by simp)

theorem readerStaticWithin {s : Invocation} (entry : Entry s) {ready after : Cursor s} {steps trace}
    (returned : ReaderReturned s ready after steps trace) : StaticWithin s.place trace := by
  intro event member a access
  have owned := returned.footprint.1 event member a access
  have readers := stackWithin entry (offset := 80) (width := 16) (by decide) (by decide)
  have writes := stackWithin entry (offset := 96) (width := 16) (by decide) (by decide)
  cases kind : a.kind <;> simp only [StaticGrant, Granted, kind]
  case fetch =>
    rw [Snappy.ReadLength.RISCV64.permitted, kind] at owned
    exact .inr (.inl owned)
  case read =>
    rw [Snappy.ReadLength.RISCV64.permitted, kind] at owned
    rcases owned with descriptor | input
    · exact .inr (.inr (.inl (containsSubregion readers descriptor)))
    · exact .inr (.inl input)
  case write =>
    rw [Snappy.ReadLength.RISCV64.permitted, kind] at owned
    exact .inl (containsSubregion writes owned)

theorem decoderWithin {s : Invocation} (entry : Entry s) {ready after : Cursor s} {n used trace}
    (layout : DecodeReady s ready n used) (returned : DecoderReturned s ready after n used trace) :
    Within s.place trace := by
  intro event member a access
  have owned := returned.accesses.1 event member a access
  have src := stackWithin entry (offset := 80) (width := 16) (by decide) (by decide)
  have dst := stackWithin entry (offset := 96) (width := 16) (by decide) (by decide)
  have input := suffixContained entry layout.suffix
  have output := destinationContained entry layout.fit
  cases kind : a.kind <;> simp only [Granted, kind]
  case fetch =>
    rw [Snappy.UncompressBlock.RISCV64.InFootprint, kind] at owned
    exact .inr (.inr owned)
  case read =>
    rw [Snappy.UncompressBlock.RISCV64.InFootprint, kind] at owned
    rcases owned with desc | result | payload | out
    · exact .inr (.inr (.inl (containsSubregion src desc)))
    · exact .inr (.inr (.inl (containsSubregion dst result)))
    · exact .inr (.inl (containsSubregion input payload))
    · exact .inr (.inr (.inr (containsSubregion output out)))
  case write =>
    rw [Snappy.UncompressBlock.RISCV64.InFootprint, kind] at owned
    exact .inr (containsSubregion output owned)


theorem decoderOwns {s : Invocation} (entry : Entry s) {ready after : Cursor s} {n used trace}
    (layout : DecodeReady s ready n used) (returned : DecoderReturned s ready after n used trace) (past : List Event) :
    OwnsEvents (BorrowedByte s.place) past trace := by
  have span := stackWithin entry (offset := 80) (width := 16) (by decide) (by decide)
  have result := stackWithin entry (offset := 96) (width := 16) (by decide) (by decide)
  have input := suffixContained entry layout.suffix
  let child := decoderInvocation ready n used
  have reflected : ∀ a, Snappy.UncompressBlock.RISCV64.BorrowedByte child.place a → BorrowedByte s.place a := by
    intro a owed
    rcases owed with desc | output | data
    · exact .inr (.inr (.inl (containsSubregion span desc)))
    · exact .inr (.inr (.inl (containsSubregion result output)))
    · exact .inr (.inl (containsSubregion input data))
  simpa only [List.append_nil] using (OwnsEvents.enlarge (front := past) reflected returned.accesses.2)

theorem noDataStaticWithin {s : Invocation} (entry : Entry s) {offset width : Nat}
    (place : offset + 4 ≤ 140 ∨ offset = 138 ∧ width = 2) :
    StaticWithin s.place [Snappy.ReadLength.RISCV64.site s.place.code offset width] := by
  intro event member
  rw [List.mem_singleton.mp member]
  exact siteGranted entry place (by simp)

private theorem stackReadOwned {s : Invocation} (entry : Entry s) {offset : Nat} (fits : offset + 8 ≤ 112) :
    StaticGrant s.place ⟨.read, s.place.stackAt offset, 8⟩ :=
  .inr (.inr (.inl (stackWithin entry (width := 8) fits (by decide))))

private theorem stackWriteOwned {s : Invocation} (entry : Entry s) {offset : Nat} (fits : offset + 8 ≤ 112) :
    StaticGrant s.place ⟨.write, s.place.stackAt offset, 8⟩ :=
  .inl (stackWithin entry (width := 8) fits (by decide))

theorem guardStaticWithin {s : Invocation} (entry : Entry s) (parsed : Bool) : StaticWithin s.place (guardTrace s.place parsed) := by
  intro event member
  unfold guardTrace at member
  rcases List.mem_cons.mp member with rfl | others
  · exact siteGranted entry (by decide) (by simp)
  · cases parsed
    · simp at others
    · unfold guardFrontTrace capacityTrace at others
      simp only [ite_true, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at others
      rcases others with (rfl | rfl | rfl | rfl) | (rfl | capacity)
      · exact siteGranted entry (by decide) (oneData (stackReadOwned entry (by decide)))
      · exact siteGranted entry (by decide) (oneData (stackReadOwned entry (by decide)))
      · exact siteGranted entry (by decide) (oneData (.inr (.inr (.inr
          ⟨Nat.le_refl _, Nat.le_refl _⟩))))
      · exact siteGranted entry (by decide) (by simp)
      · exact siteGranted entry (by decide) (by simp)
      · by_cases short : s.place.capacity < 24
        · simp [short] at capacity
        · simp only [short, decide_false, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at capacity
          rcases capacity with rfl | rfl <;> exact siteGranted entry (by decide) (by simp)

theorem packStaticWithin {s : Invocation} (entry : Entry s) :
    StaticWithin s.place (packSourceTrace s.place ++ packOutputTrace s.place) := by
  apply StaticWithin.append
  · intro event member
    simp only [packSourceTrace, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact siteGranted entry (by decide) (oneData (stackReadOwned entry (by decide)))
    · exact siteGranted entry (by decide) (by simp)
    · exact siteGranted entry (by decide) (oneData (stackWriteOwned entry (by decide)))
    · exact siteGranted entry (by decide) (oneData (stackReadOwned entry (by decide)))
    · exact siteGranted entry (by decide) (by simp)
    · exact siteGranted entry (by decide) (oneData (stackWriteOwned entry (by decide)))
  · intro event member
    simp only [packOutputTrace, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact siteGranted entry (by decide) (by simp)
    · exact siteGranted entry (by decide) (oneData (stackWriteOwned entry (by decide)))
    · exact siteGranted entry (by decide) (oneData (stackWriteOwned entry (by decide)))
    · exact siteGranted entry (by decide) (by simp)
    · exact siteGranted entry (by decide) (by simp)
    · exact siteGranted entry (by decide) (by simp)

theorem publishStaticWithin {s : Invocation} (entry : Entry s) (fit : 24 ≤ s.place.capacity) :
    StaticWithin s.place (publishTrace s.place) := by
  have cap : 24 ≤ s.place.outputRegion.size := Nat.le_trans fit (Nat.le_max_left _ _)
  intro event member
  simp only [publishTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact siteGranted entry (by decide) (oneData (stackReadOwned entry (by decide)))
  · exact siteGranted entry (by decide) (by simp)
  · exact siteGranted entry (by decide) (oneData (.inr (containsOffset entry.outputValid (width := 8) (by omega) (by decide))))
  · exact siteGranted entry (by decide) (oneData (.inr (containsOffset entry.outputValid (width := 8) (by omega) (by decide))))
  · exact siteGranted entry (by decide) (by simp)
  · exact siteGranted entry (by decide) (by simp)

theorem returnStaticWithin {s : Invocation} (entry : Entry s) : StaticWithin s.place (returnTrace s.place) := by
  apply StaticWithin.append
  · intro event member
    obtain ⟨i, inside, rfl⟩ := List.mem_map.mp member
    have bound := List.mem_range.mp inside
    exact siteGranted entry (.inl (by change 118 + 2 * i + 4 ≤ 140; omega))
      (oneData (stackReadOwned entry (by omega)))
  · intro event member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> exact siteGranted entry (by decide) (by simp)

end Snappy.Uncompress.RISCV64
