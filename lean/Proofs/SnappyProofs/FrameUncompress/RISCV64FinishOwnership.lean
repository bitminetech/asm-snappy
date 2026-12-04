import SnappyProofs.FrameUncompress.RISCV64Opening
import SnappyProofs.FrameUncompress.RISCV64Finish

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open Snappy.ReadLength.RISCV64 (Event site)
open Snappy.UncompressBlock.RISCV64 (Covers)
open SnappyProofs.RISCV64Scalar

theorem openingSlots (p : Placement) (slot : Fin 9) (i : Nat) (small : i < 8) :
    Covers (openingTrace p) (stackSlot p ⟨slot.val, by have := slot.isLt; omega⟩ + BitVec.ofNat 64 i) :=
  (frameSlotCovered p slot i small).extend.extend.extend

theorem doneOwned {start : Invocation} (entry : Entry start) (past : List Event) (offset : Nat)
    (within : offset + 6 ≤ 500)
    (covered : ∀ slot : Fin 9, ∀ i < 8,
      Covers past (stackSlot start.place ⟨slot.val, by have := slot.isLt; omega⟩ + BitVec.ofNat 64 i)) :
    Owned start.place past (doneTrace start.place offset) := by
  unfold doneTrace
  apply Owned.append
  · unfold statusTrace
    refine Owned.cons (wrapperFetch entry _ (by omega)) ?_
    split
    · exact ⟨fun _ impossible => False.elim (List.not_mem_nil impossible), trivial⟩
    · exact wrapperFetch entry _ (by omega)
  · exact epilogueOwned entry _ (fun s i small => (covered s i small).extend)

theorem publishOwned {start : Invocation} (entry : Entry start) (past : List Event)
    (capacity : 24 ≤ start.place.capacity) : Owned start.place past (publishTrace start.place) := by
  unfold publishTrace
  have consumed : start.place.consumedWord.contains start.place.consumed 8 := by
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  have pointer : start.place.outputBytes.contains (start.place.output + 8#64) 8 :=
    outputContained entry (offset := 8) (length := 8) (by change _ ≤ max 8 start.place.capacity; omega)
  have count : start.place.outputBytes.contains (start.place.output + 16#64) 8 :=
    outputContained entry (offset := 16) (length := 8) (by change _ ≤ max 8 start.place.capacity; omega)
  refine Owned.cons (wrapperWrite entry _ (by decide) _ 8 ⟨_, by simp [Placement.mutable], consumed⟩) ?_
  refine Owned.cons (wrapperFetch entry _ (by decide)) ?_
  exact Owned.cons (wrapperWrite entry _ (by decide) _ 8 ⟨_, by simp [Placement.mutable], pointer⟩)
    (wrapperWrite entry _ (by decide) _ 8 ⟨_, by simp [Placement.mutable], count⟩)

theorem publishAndReturnTrace_fixed (p : Placement) (used : Nat) :
    publishAndReturnTrace p used = publishAndReturnTrace p 0 := by
  simp only [publishAndReturnTrace, gateTrace, ite_true, List.append_nil]

theorem publishAndReturnOwned {start : Invocation} (entry : Entry start) (past : List Event)
    (m : 24 ≤ start.place.capacity) :
    Owned start.place (openingTrace start.place ++ past) (publishAndReturnTrace start.place 0) := by
  unfold publishAndReturnTrace
  simp only [gateTrace, ite_true, List.append_nil]
  apply Owned.append
  · exact Owned.cons (wrapperFetch entry _ (by decide)) (publishOwned entry _ m)
  · exact doneOwned entry _ _ (by decide) (fun slot i small => (openingSlots start.place slot i small).extend.extend)

theorem refusalOwned {start : Invocation} (entry : Entry start) (past : List Event) (why : SnappyReference.Refusal) :
    Owned start.place (openingTrace start.place ++ past) (doneTrace start.place (refusalOffset why)) :=
  doneOwned entry _ _ (by cases why <;> decide) (fun slot i small => (openingSlots start.place slot i small).extend)

end Snappy.FrameUncompress.RISCV64
