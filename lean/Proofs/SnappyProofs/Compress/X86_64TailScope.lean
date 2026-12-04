import SnappyProofs.Compress.X86_64Initialize
import SnappyProofs.Compress.X86_64Finish

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access ContainsByte DataTrace WrittenBytes KnownAfter ReadHistory)

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

private theorem varintCheck_scope {base : Val} {n : Nat} {w : Val → Prop} :
    DataTrace (fun _ => False) w (varintCheck base n) := by
  intro event seen
  simp only [varintCheck, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl <;> trivial

private theorem varintLast_scope {base addr : Val} {w : Val → Prop} (writable : w addr) :
    DataTrace (fun _ => False) w (varintLast base addr) := by
  intro event seen
  simp only [varintLast, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl <;> try trivial
  intro i inside
  have eq : i = 0 := by omega
  simpa [eq] using writable

private theorem varintMore_scope {base addr : Val} {w : Val → Prop} (writable : w addr) :
    DataTrace (fun _ => False) w (varintMore base addr) := by
  intro event seen
  simp only [varintMore, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try trivial
  intro i inside
  have eq : i = 0 := by omega
  simpa [eq] using writable

private theorem varint_scope {base addr : Val} {n fuel : Nat} {w : Val → Prop}
    (mapped : ∀ i < fuel, w (addr + BitVec.ofNat 64 i)) :
    DataTrace (fun _ => False) w (varintTrace base addr n fuel) := by
  induction fuel generalizing addr n with
  | zero => exact DataTrace.empty _ _
  | succ fuel ih =>
    rw [varintTrace]
    apply varintCheck_scope.append
    have current : w addr := by simpa using mapped 0 (by omega)
    split
    · exact varintLast_scope current
    · apply (varintMore_scope current).append
      exact ih (fun i hi => by
        rw [BitVec.add_assoc]
        change w (addr + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i))
        rw [BitVec.ofNat_add_ofNat]
        exact mapped (1 + i) (by omega))

theorem initialization_scope {s : Invocation} (capacity : s.place.required ≤ s.place.outputCapacity) :
    DataTrace (fun _ => False) (Writable s) (initTrace s.place) := by
  unfold initTrace
  apply DataTrace.append
  · apply DataTrace.append
    · intro event near
      simp only [List.mem_cons, List.not_mem_nil, or_false] at near
      rcases near with rfl | rfl | rfl | rfl <;> trivial
    · apply varint_scope
      intro i width
      rw [body_starts]
      have fit : (24 + i) + 1 ≤ s.place.outputCapacity := by
        unfold Placement.required SnappyReference.blockBound at capacity
        omega
      exact writable_output (by omega : 8 ≤ 24 + i) fit ⟨0, by decide, by simp [Placement.bodyAt]⟩
  · intro event near
    simp only [List.mem_cons, List.not_mem_nil, or_false] at near
    rcases near with rfl | rfl | rfl | rfl | rfl <;> try trivial
    exact fun i width => writable_work (local_word_in_work (i := 0) (by decide) (by simpa using
      (show ContainsByte s.place.localBase 8 (s.place.localBase + BitVec.ofNat 64 i) from ⟨i, width, rfl⟩)))

theorem init_cursor_seed {s : Invocation} {a : Val} (hit : ContainsByte s.place.localBase 8 a) :
    WrittenBytes (initTrace s.place) a := by
  refine ⟨s.place.localBase, 8, List.mem_append_right _ ?_, hit⟩
  simp

def FinishRead (s : Invocation) (a : Val) : Prop :=
  SavedRead s a ∨ ContainsByte s.place.localBase 8 a

theorem success_tail_scope {s : Invocation} (capacity : 24 ≤ s.place.outputCapacity) :
    DataTrace (FinishRead s) (Writable s) (successTail s.place) := by
  unfold successTail
  refine DataTrace.append (DataTrace.append ?_ ?_) (restore_scope.weaken (fun _ hit => .inl hit) (fun _ hit => hit))
  · intro event near
    simp only [chunkCheckTrace, List.mem_cons, List.not_mem_nil, or_false] at near
    rcases near with rfl | rfl | rfl | rfl <;> trivial
  · intro event near
    simp only [publishTrace, List.mem_cons, List.not_mem_nil, or_false] at near
    rcases near with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> try trivial
    · exact fun i inside => .inr ⟨i, inside, rfl⟩
    · exact fun i inside => writable_output (offset := 8) (size := 8) (by decide) (by omega) ⟨i, inside, rfl⟩
    · exact fun i inside => writable_output (offset := 16) (size := 8) (by decide) capacity ⟨i, inside, rfl⟩

theorem finish_readable {s : Invocation} {a : Val} (readable : FinishRead s a) :
    Borrowed s a ∨ Writable s a := by
  rcases readable with saved | cursor
  · exact restore_readable saved
  · exact .inr (writable_work (local_word_in_work (i := 0) (by decide) (by simpa using cursor)))

theorem success_tail_history {s : Invocation} {prior : List Access}
    (capacity : 24 ≤ s.place.outputCapacity)
    (saved : ∀ a, s.place.savedStack.contains a → WrittenBytes prior a)
    (cursor : ∀ a, ContainsByte s.place.localBase 8 a → WrittenBytes prior a) :
    ReadHistory (KnownAfter (Borrowed s) prior) (successTail s.place) := by
  apply ReadHistory.from_bounds (success_tail_scope capacity)
  rintro addr ((bank | link) | slot)
  · exact .inr (saved addr bank)
  · exact .inl (.inr (.inr (.inl link)))
  · exact .inr (cursor addr slot)

theorem large_tail_scope {s : Invocation} : DataTrace (SavedRead s) (Writable s) (largeTail s.place) := by
  unfold largeTail
  apply DataTrace.append _ restore_scope
  intro event near
  simp only [List.mem_cons, List.not_mem_nil, or_false] at near
  rcases near with rfl | rfl <;> trivial

theorem short_tail_scope {s : Invocation} : DataTrace (SavedRead s) (Writable s) (shortTail s.place) := by
  unfold shortTail
  apply DataTrace.append _ restore_scope
  intro event near
  simp only [List.mem_cons, List.not_mem_nil, or_false] at near
  rcases near with rfl | rfl | rfl | rfl <;> trivial

theorem refused_history {s : Invocation} {tail : List Access} (scope : DataTrace (SavedRead s) (Writable s) tail) :
    ReadHistory (KnownAfter (Borrowed s) (guardedTrace s.place)) tail := by
  apply ReadHistory.from_bounds scope
  rintro addr (bank | link)
  · exact .inr (guarded_bank_seed bank)
  · exact .inl (.inr (.inr (.inl link)))

end Snappy.Compress.X86_64
