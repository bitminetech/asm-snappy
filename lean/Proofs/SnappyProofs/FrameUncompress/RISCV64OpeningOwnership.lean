import SnappyProofs.FrameUncompress.RISCV64LocalGrants
import SnappyProofs.FrameUncompress.RISCV64Capacity
import SnappyProofs.FrameUncompress.RISCV64Exit

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Region site containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (containedAt)
open Snappy.UncompressBlock.RISCV64 (Covers)

theorem frameSlotCovered (p : Placement) (slot : Fin 9) (j : Nat) (small : j < 8) :
    Covers (frameEvents p) (stackSlot p ⟨slot.val, by have := slot.isLt; omega⟩ + BitVec.ofNat 64 j) := by
  have present : frameSave p slot.val ∈ frameEvents p := by
    unfold frameEvents
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, List.mem_range.mpr slot.isLt, rfl⟩)
  exact coverSiteStore present small

theorem prologueOwned {start : Invocation} (entry : Entry start) (prior : List Event) :
    Owned start.place prior (frameEvents start.place) := by
  let p := start.place
  have frame : p.frame ∈ p.mutable := by simp [p, Placement.mutable]
  have saves (indices : List Nat) (fit : ∀ i ∈ indices, i < 9) (history : List Event) :
      Owned p history (indices.map (frameSave p)) := by
    induction indices generalizing history with
    | nil => exact ⟨fun _ impossible => False.elim (List.not_mem_nil impossible), trivial⟩
    | cons i rest ih =>
      have range := fit i (by simp)
      have room := stackContained entry (offset := 8 * i) (length := 8) (by omega)
      unfold List.map
      refine Owned.cons (wrapperWrite entry history (offset := 2 * (i + 1)) (width := 2)
        (by omega) _ 8 ⟨p.frame, frame, room⟩) ?_
      exact ih (fun j there => fit j (List.mem_cons_of_mem _ there)) _
  exact Owned.cons (wrapperFetch entry prior (offset := 0) (width := 2) (by decide))
    (saves (List.range 9) (fun _ member => List.mem_range.mp member) _)

private theorem headerReadLane {start : Invocation} (entry : Entry start)
    {offset i : Nat} (fits : offset + 8 ≤ 24) (lane : i < 8) :
    BorrowedAt start.place (start.place.input + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
  have member : start.place.header ∈ start.place.borrowed := by simp [Placement.borrowed]
  have valid := entry.mapped _ (List.mem_append_left _ (List.mem_append_right _ member))
  have whole := containsOffset valid (offset := offset) (width := 8) (by exact fits) (by decide)
  exact .inl ⟨start.place.header, member, (containedAt valid whole lane).2⟩

private theorem wantedReadLane {start : Invocation} (entry : Entry start) {i : Nat} (lane : i < 8) :
    BorrowedAt start.place (start.place.wanted + BitVec.ofNat 64 i) := by
  have member : start.place.wantedWord ∈ start.place.borrowed := by simp [Placement.borrowed]
  have valid := entry.mapped _ (List.mem_append_left _ (List.mem_append_right _ member))
  have whole : start.place.wantedWord.contains start.place.wanted 8 := by
    have all := containsOffset valid (offset := 0) (width := 8) (by change 8 ≤ 8; decide) (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Placement.wantedWord] using all
  exact .inl ⟨start.place.wantedWord, member, (containedAt valid whole lane).2⟩

private theorem capReadLane {start : Invocation} (entry : Entry start) {i : Nat} (lane : i < 8) :
    BorrowedAt start.place (start.place.output + BitVec.ofNat 64 i) := by
  have valid : (⟨start.place.output, 8⟩ : Region).valid := by
    have h := entry.outputEnd
    change start.place.output.toNat + max 8 start.place.capacity < 2^64 at h
    change start.place.output.toNat + 8 ≤ 2^64
    omega
  exact .inr (containsOffset valid (offset := i) (width := 1) (by change _ ≤ 8; omega) (by decide))

theorem argumentsOwned {start : Invocation} (entry : Entry start) (prior : List Event) :
    Owned start.place prior (argumentEvents start.place) := by
  unfold argumentEvents
  refine Owned.cons (wrapperBorrow entry _ (by decide) _ _ (fun _ i => headerReadLane entry (offset := 8) (by decide) i)) ?_
  refine Owned.cons (wrapperFetch entry _ (by decide)) ?_
  refine Owned.cons (wrapperBorrow entry _ (by decide) _ _ (fun _ i => headerReadLane entry (offset := 16) (by decide) i)) ?_
  refine Owned.cons (wrapperBorrow entry _ (by decide) _ _ (fun _ i => wantedReadLane entry i)) ?_
  refine Owned.cons (wrapperFetch entry _ (by decide)) ?_
  refine Owned.cons (wrapperFetch entry _ (by decide)) ?_
  exact wrapperBorrow entry _ (by decide) _ _ (fun _ i => capReadLane entry i)

theorem capacityOwned {start : Invocation} (entry : Entry start) (prior : List Event) :
    Owned start.place prior (capacityEvents start.place) := by
  unfold capacityEvents
  refine Owned.cons (wrapperFetch entry _ (by decide)) ?_
  refine Owned.cons (wrapperFetch entry _ (by decide)) ?_
  split
  · exact ⟨fun _ empty => False.elim (List.not_mem_nil empty), trivial⟩
  · exact Owned.cons (wrapperFetch entry _ (by decide)) (wrapperFetch entry _ (by decide))

theorem epilogueOwned {start : Invocation} (entry : Entry start) (prior : List Event)
    (initialized : ∀ slot : Fin 9, ∀ i < 8,
      Covers prior (stackSlot start.place ⟨slot.val, by have := slot.isLt; omega⟩ + BitVec.ofNat 64 i)) :
    Owned start.place prior (returnTrace start.place) := by
  have restores (indices : List Nat) (fit : ∀ i ∈ indices, i < 9) (history : List Event)
      (saved : ∀ slot : Fin 9, ∀ i < 8,
        Covers history (stackSlot start.place ⟨slot.val, by have := slot.isLt; omega⟩ + BitVec.ofNat 64 i)) :
      Owned start.place history (indices.map (restoreEvent start.place)) := by
    induction indices generalizing history with
    | nil => exact ⟨fun _ empty => False.elim (List.not_mem_nil empty), trivial⟩
    | cons i rest ih =>
      have bound := fit i (by simp)
      let slot : Fin 16 := ⟨i, by omega⟩
      have restore : Owned start.place history [restoreEvent start.place i] :=
        wrapperPrivateRead entry history (offset := 476 + 2 * i) (width := 2) (by omega) (stackSlot start.place slot)
          8 (fun _ lane => .inl (frameReadLane entry slot lane)) (fun j small => saved ⟨i, bound⟩ j small)
      exact Owned.cons restore (ih (fun j member => fit j (List.mem_cons_of_mem _ member)) _
        (fun slot j lane => (saved slot j lane).extend))
  unfold returnTrace
  exact (restores (List.range 9) (fun _ has => List.mem_range.mp has) prior initialized).append
    (Owned.cons (wrapperFetch entry _ (by decide)) (wrapperFetch entry _ (by decide)))

end Snappy.FrameUncompress.RISCV64
