import SnappyProofs.Compress.RISCV64Ownership
import SnappyProofs.Compress.RISCV64Prelude

noncomputable section

namespace Snappy.Compress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Access Event Region instructionFetch containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (containedAt)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents Covers)

theorem headerValid {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) :
    start.place.header.valid := by
  have facts := entry.inputGeometric
  have valid := entry.valid start.place.input (by simp)
  unfold Region.valid at valid ⊢
  change start.place.input.base.toNat + 24 ≤ 2 ^ 64
  omega

theorem headerBorrowed {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    {offset : Nat} (fits : offset + 8 ≤ 24) :
    Borrowed start.place (start.place.input.base + BitVec.ofNat 64 offset) 8 ∧
      ∀ i < 8, Borrowed start.place (start.place.input.base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) 1 := by
  have h := headerValid entry
  have bounds := containsOffset h fits (by decide : 0 < 8)
  exact ⟨.inl bounds, fun i small => .inl (containedAt h bounds small).2⟩

theorem capacityBorrowed {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) :
    Borrowed start.place start.place.output.base 8 ∧
      ∀ i < 8, Borrowed start.place (start.place.output.base + BitVec.ofNat 64 i) 1 := by
  have valid := entry.valid start.place.output (by simp)
  have minimum := entry.outputGeometric.1
  let word : Region := ⟨start.place.output.base, 8⟩
  have wordValid : word.valid := by
    unfold Region.valid at valid ⊢
    change start.place.output.base.toNat + 8 ≤ 2 ^ 64
    omega
  have bound : word.contains start.place.output.base 8 := ⟨Nat.le_refl _, Nat.le_refl _⟩
  exact ⟨.inr (.inr (.inr bound)), fun i small => .inr (.inr (.inr (containedAt wordValid bound small).2))⟩

theorem scratchBorrowed {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) :
    Borrowed start.place start.place.scratch.base 8 ∧
      ∀ i < 8, Borrowed start.place (start.place.scratch.base + BitVec.ofNat 64 i) 1 := by
  have valid := entry.valid start.place.scratch (by simp)
  have minimum := entry.scratchGeometric.1
  have wordValid : start.place.scratchHeader.valid := by
    unfold Region.valid at valid ⊢
    change start.place.scratch.base.toNat + 8 ≤ 2 ^ 64
    omega
  have bound : start.place.scratchHeader.contains start.place.scratch.base 8 := ⟨Nat.le_refl _, Nat.le_refl _⟩
  exact ⟨.inr (.inr (.inl bound)), fun i small => .inr (.inr (.inl (containedAt wordValid bound small).2))⟩

theorem scopedFrameSave {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (past : List Event) (i : Nat) (inside : i < 9) :
    Scoped raw start past [frameSaveEvent start.place i] := by
  apply scopedWrite entry past (2 * (i + 1)) 2 8 (start.place.stackAt (8 * i)) (by omega)
  exact .inl (stackWithin entry (by omega : 8 * i + 8 ≤ 112) (by decide))

theorem scopedPrologue {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (past : List Event) : Scoped raw start past (prologueTrace start.place) := by
  have stores (indices : List Nat) (fits : ∀ i ∈ indices, i < 9) (prior : List Event) :
      Scoped raw start prior (indices.map (frameSaveEvent start.place)) := by
    induction indices generalizing prior with
    | nil => exact Scoped.empty _ _ _
    | cons i rest ih =>
      exact (scopedFrameSave entry prior i (fits i List.mem_cons_self)).append
        (ih (fun j member => fits j (List.mem_cons_of_mem _ member)) _)
  exact (scopedPure entry past 0 2 (by decide)).append
    (stores (List.range 9) (fun _ h => List.mem_range.mp h) _)

theorem scopedFront {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (prior : List Event) : Scoped raw start prior (frontTrace start.place) := by
  have word8 := headerBorrowed entry (by decide : 8 + 8 ≤ 24)
  have word16 := headerBorrowed entry (by decide : 16 + 8 ≤ 24)
  unfold frontTrace
  refine (scopedRead entry prior 20 4 8 (start.place.input.base + 8#64) (by decide)
    (.inl word8.1) (fun i small => .inl (word8.2 i small))).append ?_
  refine (scopedPure entry _ 24 4 (by decide)).append ?_
  refine (scopedRead entry _ 28 4 8 (start.place.input.base + 16#64) (by decide)
    (.inl word16.1) (fun i small => .inl (word16.2 i small))).append ?_
  refine (scopedPure entry _ 32 2 (by decide)).append ((scopedPure entry _ 34 2 (by decide)).append ?_)
  exact (scopedPure entry _ 36 2 (by decide)).append (scopedPure entry _ 38 4 (by decide))

theorem scopedHeader {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (past : List Event) : Scoped raw start past (headerTrace start.place) :=
  ((scopedPrologue entry past).append (scopedFront entry _)).append (scopedPure entry _ 42 4 (by decide))

theorem scopedScratch {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (prior : List Event) : Scoped raw start prior (scratchTrace start.place) := by
  have permissions := scratchBorrowed entry
  exact (scopedRead entry prior 46 4 8 start.place.scratch.base (by decide)
    (.inl permissions.1) (fun i small => .inl (permissions.2 i small))).append
    ((scopedPure entry _ 50 2 (by decide)).append
      ((scopedPure entry _ 52 2 (by decide)).append (scopedPure entry _ 54 4 (by decide))))

theorem scopedSizeCall {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (prior : List Event) : Scoped raw start prior (capacityCallTrace start.place) :=
  (scopedPure entry prior 58 2 (by decide)).append (scopedPure entry _ 60 4 (by decide))

theorem scopedSizeTrace {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (prior : List Event) : Scoped raw start prior (sizingSuccessTrace start.place) := by
  have word := headerBorrowed entry (by decide : 16 + 8 ≤ 24)
  have stack : Writable start.place (start.place.stackAt 80) 8 :=
    .inl (stackWithin entry (by decide : 80 + 8 ≤ 112) (by decide))
  have about (rows : List Snappy.CompressSize.RISCV64.Site)
      (small : ∀ row ∈ rows, row.offset + 4 ≤ 64) (past : List Event) :
      Scoped raw start past (rows.map (Size.event start.place)) := by
    induction rows generalizing past with
    | nil => exact Scoped.empty _ _ _
    | cons row tail ih =>
      refine (Scoped.singleton ?_ ?_).append (ih (fun next member => small next (List.mem_cons_of_mem _ member)) _)
      · intro event inside
        unfold Size.event at inside
        rcases List.mem_append.mp inside with pc | data
        · obtain ⟨kind, grant⟩ := fetchRange (sizeCodeValid entry) (small row List.mem_cons_self) _ pc
          unfold AccessWithin
          rw [kind]
          exact ⟨start.place.sizeCode, sizeListed, grant⟩
        · split at data
          · have selected := List.mem_singleton.mp data
            subst event
            exact .inl word.1
          · split at data
            · have selected := List.mem_singleton.mp data
              subst event
              exact stack
            · exact False.elim (List.not_mem_nil data)
      · intro event inside isRead i smaller
        unfold Size.event at inside
        rcases List.mem_append.mp inside with pc | data
        · exact False.elim (fetchNeverReads pc isRead)
        · split at data
          · have selected := List.mem_singleton.mp data
            subst event
            exact .inl (word.2 i smaller)
          · split at data
            · have selected := List.mem_singleton.mp data
              subst event
              cases isRead
            · exact False.elim (List.not_mem_nil data)
  apply about
  decide +kernel

theorem sizeTraceWritesCursor (p : Placement) (earlier : List Event) :
    ∀ i < 8, Covers (earlier ++ sizingSuccessTrace p) (p.stackAt 80 + BitVec.ofNat 64 i) := by
  intro i small
  let op : Access := ⟨.write, p.stackAt 80, 8⟩
  let row := Snappy.CompressSize.RISCV64.sites[17]'(by decide +kernel)
  refine ⟨Size.event p row, List.mem_append_right _ ?_, op, ?_, rfl, i, small, rfl⟩
  · unfold sizingSuccessTrace
    apply List.mem_map_of_mem
    have recorded : row ∈ Snappy.CompressSize.RISCV64.imageStore := by
      change row ∈ [row]
      exact List.mem_cons_self
    exact List.mem_append_left _ (List.mem_append_right _ recorded)
  · unfold Size.event
    exact List.mem_append_right _ (List.mem_singleton_self op)

theorem scopedOutputGate {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (past : List Event)
    (cursorWritten : ∀ i < 8, Covers past (start.place.stackAt 80 + BitVec.ofNat 64 i)) :
    Scoped raw start past (outputGateTrace start.place) := by
  have capacity := capacityBorrowed entry
  have stack : Readable start.place (start.place.stackAt 80) 8 :=
    .inr (.inl (stackWithin entry (by decide : 80 + 8 ≤ 112) (by decide)))
  exact (scopedRead entry past 64 2 8 (start.place.stackAt 80) (by decide)
    stack (fun i small => .inr (cursorWritten i small))).append
    ((scopedRead entry _ 66 4 8 start.place.output.base (by decide)
      (.inl capacity.1) (fun i small => .inl (capacity.2 i small))).append (scopedPure entry _ 70 4 (by decide)))

theorem scopedSizingWindow {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (past : List Event) :
    Scoped raw start past (sizingWindowTrace start.place) := by
  have core := (scopedSizeCall entry past).append (scopedSizeTrace entry _)
  refine core.append (scopedOutputGate entry _ ?_)
  intro i small
  simpa only [List.append_assoc] using sizeTraceWritesCursor start.place (past ++ capacityCallTrace start.place) i small

end Snappy.Compress.RISCV64
