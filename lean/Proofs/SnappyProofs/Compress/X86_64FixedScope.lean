import SnappyProofs.Compress.X86_64Prelude
import SnappyProofs.Compress.X86_64ChunkScope
import SnappyProofs.Compress.X86_64ReturnFrame

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access ContainsByte DataTrace WrittenBytes KnownAfter ReadHistory)

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

theorem savedStack_base (p : Placement) :
    p.savedStack.base = p.entryStack - 48#64 := by
  change p.entryStack - 152#64 + 104#64 = p.entryStack - 48#64
  bv_omega

theorem saved_slot {p : Placement} {offset size : Nat} (fits : offset + size ≤ 48)
    {a : Val} (touch : ContainsByte (p.entryStack - 48#64 + BitVec.ofNat 64 offset) size a) :
    p.savedStack.contains a := by
  rw [← savedStack_base] at touch
  exact slice_contains (parent := p.savedStack) (by exact fits) touch

theorem bank_seed {s : Invocation} {a : Val} (saved : s.place.savedStack.contains a) :
    WrittenBytes (bankTrace s.place.code s.place.entryStack) a := by
  obtain ⟨i, inside, eq⟩ := saved
  change i < 48 at inside
  change a = s.place.savedStack.base + BitVec.ofNat 64 i at eq
  rw [savedStack_base] at eq
  let slot := i / 8
  have bank : slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 ∨ slot = 4 ∨ slot = 5 := by
    unfold slot
    omega
  have found : .write (s.place.entryStack - 48#64 + BitVec.ofNat 64 (8 * slot)) 8 ∈
      bankTrace s.place.code s.place.entryStack := by
    have address {n : Nat} (fit : n ≤ 5) :
        s.place.entryStack - 48#64 + BitVec.ofNat 64 (8 * n) =
          s.place.entryStack - BitVec.ofNat 64 (48 - 8 * n) := by bv_omega
    rw [address (by unfold slot; omega)]
    rcases bank with h | h | h | h | h | h <;> simp [bankTrace, h]
  refine ⟨_, 8, found, i % 8, by omega, ?_⟩
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have decomposed : 8 * slot + i % 8 = i := by unfold slot; omega
  rw [decomposed]
  exact eq

theorem guarded_bank_seed {s : Invocation} {a : Val} (saved : s.place.savedStack.contains a) :
    WrittenBytes (guardedTrace s.place) a := by
  obtain ⟨base, width, member, inside⟩ := bank_seed saved
  refine ⟨base, width, ?_, inside⟩
  unfold guardedTrace frontTrace
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ member))

private theorem bank_scope {s : Invocation} :
    DataTrace (Borrowed s) (Writable s) (bankTrace s.place.code s.place.entryStack) := by
  have admitWord {off depth : Nat} (fits : off + 8 ≤ 48) (sum : off + depth = 48) :
      ∀ i < 8, Writable s (s.place.entryStack - BitVec.ofNat 64 depth + BitVec.ofNat 64 i) := by
    intro i inside
    apply Or.inl
    apply stack_saved_contains
    apply saved_slot (offset := off) fits
    refine ⟨i, inside, ?_⟩
    bv_omega
  intro event member
  simp only [bankTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> try trivial
  · exact admitWord (off := 40) (depth := 8) (by decide) (by decide)
  · exact admitWord (off := 32) (depth := 16) (by decide) (by decide)
  · exact admitWord (off := 24) (depth := 24) (by decide) (by decide)
  · exact admitWord (off := 16) (depth := 32) (by decide) (by decide)
  · exact admitWord (off := 8) (depth := 40) (by decide) (by decide)
  · exact admitWord (off := 0) (depth := 48) (by decide) (by decide)

private theorem headers_scope {s : Invocation} :
    DataTrace (Borrowed s) (Writable s) (headerTrace s.place.code s.place.header) := by
  have field {off : Nat} (fits : off + 8 ≤ 24) :
      ∀ i < 8, Borrowed s (s.place.header + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
    intro i width
    exact .inl (slice_contains (parent := s.place.inputHeader) (offset := off) (size := 8) fits ⟨i, width, rfl⟩)
  intro event member
  simp only [headerTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> try trivial
  · exact field (off := 8) (by decide)
  · exact field (off := 16) (by decide)

private theorem length_scope {s : Invocation} :
    DataTrace (Borrowed s) (Writable s) (lengthTrace s.place) := by
  intro event member
  simp only [lengthTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

private theorem scratch_scope {s : Invocation} :
    DataTrace (Borrowed s) (Writable s) (scratchTrace s.place) := by
  intro event member
  simp only [scratchTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;> try trivial
  exact fun i inside => .inr (.inr (.inr (.inl ⟨i, inside, rfl⟩)))

private theorem sizing_scope {s : Invocation} :
    DataTrace (Borrowed s) (Writable s) (sizingTrace s.place) := by
  intro event member
  simp only [sizingTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

private theorem output_gate_scope {s : Invocation} :
    DataTrace (Borrowed s) (Writable s)
      (outputGateTrace s.place.code s.place.target s.place.outputCapacity (guardedPC s.place)) := by
  intro event member
  unfold outputGateTrace at member
  rcases List.mem_append.mp member with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try trivial
    exact fun i inside => .inr (.inr (.inr (.inr ⟨i, inside, rfl⟩)))
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst event
      trivial
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> trivial

theorem guarded_scope {s : Invocation} :
    DataTrace (Borrowed s) (Writable s) (guardedTrace s.place) := by
  unfold guardedTrace frontTrace
  apply ((bank_scope.append headers_scope).append length_scope).append
  split
  · exact DataTrace.empty _ _
  · apply scratch_scope.append
    split
    · exact DataTrace.empty _ _
    · exact sizing_scope.append output_gate_scope

def SavedRead (s : Invocation) (a : Val) : Prop :=
  s.place.savedStack.contains a ∨ s.place.returnSlot.contains a

theorem restore_scope {s : Invocation} :
    DataTrace (SavedRead s) (Writable s) (restoreTrace s.place.code s.place.localBase s.place.caller) := by
  have bank {i : Nat} (fits : i + 8 ≤ 48) :
      ∀ j < 8, SavedRead s (s.place.localBase + BitVec.ofNat 64 (40 + i) + BitVec.ofNat 64 j) := by
    intro j inside
    left
    apply saved_slot (offset := i) (size := 8) fits
    refine ⟨j, inside, ?_⟩
    unfold Placement.localBase
    rw [← BitVec.ofNat_add_ofNat]
    bv_omega
  intro event member
  simp only [restoreTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try trivial
  · exact bank (i := 0) (by decide)
  · exact bank (i := 8) (by decide)
  · exact bank (i := 16) (by decide)
  · exact bank (i := 24) (by decide)
  · exact bank (i := 32) (by decide)
  · exact bank (i := 40) (by decide)
  · intro i inside
    right
    refine ⟨i, inside, ?_⟩
    change s.place.entryStack - 88#64 + 88#64 + BitVec.ofNat 64 i =
      s.place.entryStack + BitVec.ofNat 64 i
    rw [BitVec.sub_add_cancel]

theorem restore_readable {s : Invocation} {a : Val} (hit : SavedRead s a) :
    Borrowed s a ∨ Writable s a := by
  rcases hit with stack | link
  · exact .inr (.inl (stack_saved_contains stack))
  · exact .inl (.inr (.inr (.inl link)))

theorem restore_history {s : Invocation} {earlier : List Access}
    (save : ∀ a, s.place.savedStack.contains a → WrittenBytes earlier a) :
    ReadHistory (KnownAfter (Borrowed s) earlier) (restoreTrace s.place.code s.place.localBase s.place.caller) := by
  apply ReadHistory.from_bounds restore_scope
  rintro a (stack | link)
  · exact .inr (save a stack)
  · exact .inl (.inr (.inr (.inl link)))

end Snappy.Compress.X86_64
