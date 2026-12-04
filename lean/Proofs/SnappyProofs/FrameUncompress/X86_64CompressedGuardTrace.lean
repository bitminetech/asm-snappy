import SnappyProofs.FrameUncompress.X86_64CompressedOwnership
import SnappyProofs.FrameUncompress.X86_64CompressedLimits

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access Region)
open Snappy.GetUncompressedLength.X86_64 (containsTrans validSubregion)

theorem compressedLimitOwned {start : Invocation} (entry : Entry start)
    (past : List (List Access)) (declared : Nat) :
    OwnsRows start.place past (compressedLimitEvents start.place declared) := by
  unfold compressedLimitEvents
  by_cases over : 65536 < declared
  · simp only [ite_eq_left over, List.append_nil, DataGate.events, DataGate.start, DataGate.length]
    exact .step (compressedFetchOwned entry (by decide)) (.step (compressedFetchOwned entry (by decide)) .empty)
  · simp only [ite_eq_right over, DataGate.events, DataGate.start, DataGate.length, blockSlackEvents]
    exact .step (compressedFetchOwned entry (by decide)) (.step (compressedFetchOwned entry (by decide))
      (.step (compressedFetchOwned entry (by decide)) (.step (compressedFetchOwned entry (by decide))
        (.step (compressedFetchOwned entry (by decide)) (.step (compressedFetchOwned entry (by decide)) .empty)))))

theorem compressedAdjustmentOwned {start : Invocation} (entry : Entry start) {past : List (List Access)}
    (sourceWritten : ∀ a, (localSlot start.place 8 16).contains a 1 → Written past a) :
    OwnsRows start.place past (blockAdjustEvents start.place) := by
  have sourceRegion : start.place.scratch ∈ start.place.mutable := by simp [Placement.mutable]
  have desc := localOwned entry (offset := 8) (width := 16) (by decide) (by decide)
  have valid := validSubregion (entry.mutableValid sourceRegion) desc
  have first : (localSlot start.place 8 16).contains (start.place.frameStart + 8#64) 8 :=
    ⟨Nat.le_refl _, by change (start.place.frameStart + 8#64).toNat + 8 ≤
      (start.place.frameStart + 8#64).toNat + 16; omega⟩
  have second : (localSlot start.place 8 16).contains (start.place.frameStart + 16#64) 8 := by
    have offset₈ := localNat entry (offset := 8) (by decide)
    have offset₁₆ := localNat entry (offset := 16) (by decide)
    change (start.place.frameStart + 8#64).toNat ≤ (start.place.frameStart + 16#64).toNat ∧
      (start.place.frameStart + 16#64).toNat + 8 ≤ (start.place.frameStart + 8#64).toNat + 16
    rw [offset₈, offset₁₆]
    omega
  have read (later : List (List Access)) (base : Val) (inside : (localSlot start.place 8 16).contains base 8) :
      Owned start.place (past ++ later) ⟨.read, base, 8⟩ := by
    apply ownsReadback entry (.inl (containsTrans desc inside))
    intro address actual
    obtain ⟨i, lane, rfl⟩ := actual
    exact (sourceWritten _ (laneInRegion valid inside lane)).before
  unfold blockAdjustEvents
  refine compressedRowOwned entry (by decide) ?_ (compressedRowOwned entry (by decide) ?_ .empty)
  · intro operation occurs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at occurs
    rcases occurs with rfl | rfl
    · simpa only [List.append_nil] using read [] _ first
    · exact compressedStackWrite entry (offset := 8) (by decide)
  · intro operation occurs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at occurs
    rcases occurs with rfl | rfl
    · exact read _ _ second
    · exact compressedStackWrite entry (offset := 16) (by decide)

end Snappy.FrameUncompress.X86_64
