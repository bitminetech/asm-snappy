import SnappyProofs.FrameUncompress.X86_64PhaseScopes
import SnappyProofs.FrameUncompress.X86_64EntrySchedule

namespace Snappy.FrameUncompress.X86_64

set_option maxHeartbeats 3000000

open X86
open Snappy.ReadLength.X86_64 (Access containsOffset)

structure EntryWritten (p : Placement) (past : List (List Access)) : Prop where
  word48 : LocalWordWritten p 48 past
  word64 : LocalWordWritten p 64 past
  word72 : LocalWordWritten p 72 past
  word80 : LocalWordWritten p 80 past
  word88 : LocalWordWritten p 88 past
  word96 : LocalWordWritten p 96 past
  word104 : LocalWordWritten p 104 past

theorem EntryWritten.extend {p : Placement} {past : List (List Access)} (known : EntryWritten p past)
    (after : List (List Access)) : EntryWritten p (past ++ after) :=
  ⟨known.word48.extend _, known.word64.extend _, known.word72.extend _, known.word80.extend _,
    known.word88.extend _, known.word96.extend _, known.word104.extend _⟩

set_option maxRecDepth 25000 in
theorem entryWritten (start : Invocation) : EntryWritten start.place (entryEvents start) := by
  have norm (d n : Nat) (eq : 112 = d + n) :
      start.place.frameStart + 112#64 - BitVec.ofNat 64 d =
        start.place.frameStart + BitVec.ofNat 64 n := by
    have h := congrArg (BitVec.ofNat 64) eq
    rw [BitVec.ofNat_add] at h
    change 112#64 = _ at h
    rw [h]
    bv_omega
  unfold entryEvents saveTrace
  rw [norm 8 104 (by decide), norm 16 96 (by decide), norm 24 88 (by decide),
    norm 32 80 (by decide), norm 40 72 (by decide), norm 48 64 (by decide)]
  constructor
  · exact storedLocal 32 5 (by simp [argumentTrace, fetchEvent])
  · exact storedLocal 8 2 (by simp [fetchEvent])
  · exact storedLocal 6 2 (by simp [fetchEvent])
  · exact storedLocal 4 2 (by simp [fetchEvent])
  · exact storedLocal 2 2 (by simp [fetchEvent])
  · exact storedLocal 1 1 (by simp [fetchEvent])
  · exact storedLocal 0 1 (by simp [fetchEvent])

local macro "scope_fixed_row" : tactic =>
  `(tactic| (apply OwnsRows.step <;>
    try (intro access present; simp [fetchEvent] at present; (first | subst access | (rcases present with equal | equal <;> subst access)))))

set_option maxRecDepth 25000 in
theorem entryScope {start : Invocation} (entry : Entry start) (history : List (List Access)) :
    OwnsRows start.place history (entryEvents start) := by
  unfold entryEvents
  apply OwnsRows.append ((saveScope entry _).append (argumentScope entry _))
  unfold capacityTrace
  by_cases small : start.place.capacity < 24 <;> simp only [small, ite_true, ite_false, List.cons_append, List.nil_append]
  all_goals repeat' scope_fixed_row
  all_goals first | exact OwnsRows.empty | apply ownsWrapperFetchAt entry <;> decide

set_option maxRecDepth 25000 in
theorem acceptedScope {start : Invocation} (entry : Entry start) (past : List (List Access)) :
    OwnsRows start.place past (acceptedEvents start.place) := by
  unfold acceptedEvents
  repeat' scope_fixed_row
  all_goals first | exact OwnsRows.empty | apply ownsWrapperFetchAt entry <;> decide

set_option maxRecDepth 25000 in
theorem exitScope {start : Invocation} (entry : Entry start) (past : List (List Access))
    (saved : EntryWritten start.place past) : OwnsRows start.place past (exitEvents start.place) := by
  unfold exitEvents
  repeat' scope_fixed_row
  all_goals first
    | exact OwnsRows.empty
    | apply ownsWrapperFetchAt entry <;> decide
    | exact ownsReturnWord entry
    | exact readStoredLocal entry (by decide) (by decide) (fun a h => (saved.word64 a h).before)
    | exact readStoredLocal entry (by decide) (by decide) (fun a h => (saved.word72 a h).before.before)
    | exact readStoredLocal entry (by decide) (by decide) (fun a h => (saved.word80 a h).before.before.before)
    | exact readStoredLocal entry (by decide) (by decide) (fun a h => (saved.word88 a h).before.before.before.before)
    | exact readStoredLocal entry (by decide) (by decide) (fun a h => (saved.word96 a h).before.before.before.before.before)
    | exact readStoredLocal entry (by decide) (by decide) (fun a h => (saved.word104 a h).before.before.before.before.before.before)

set_option maxRecDepth 25000 in
theorem refusalScope {start : Invocation} (entry : Entry start) (past : List (List Access)) (r : Refusal) :
    OwnsRows start.place past (refusalEvents start.place.code r) := by
  cases r <;> simp [refusalEvents, Refusal.offset]
  all_goals repeat' scope_fixed_row
  all_goals first | exact OwnsRows.empty | apply ownsWrapperFetchAt entry <;> decide

set_option maxRecDepth 25000 in
theorem gateScope {start : Invocation} (entry : Entry start) (past : List (List Access)) (produced : Nat) :
    OwnsRows start.place past (gateTrace start.place produced) := by
  unfold gateTrace
  by_cases complete : produced = start.place.length <;>
    simp only [complete, ite_true, ite_false, List.cons_append, List.nil_append]
  all_goals repeat' scope_fixed_row
  all_goals first | exact OwnsRows.empty | apply ownsWrapperFetchAt entry <;> decide

set_option maxRecDepth 25000 in
theorem publishScope {start : Invocation} (entry : Entry start) (past : List (List Access))
    (capacity : 24 ≤ start.place.capacity) (saved : EntryWritten start.place past) :
    OwnsRows start.place past (publishEvents start.place) := by
  have consumed : start.place.consumedWord ∈ start.place.mutable := by simp [Placement.mutable]
  have output : start.place.outputBytes ∈ start.place.mutable := by simp [Placement.mutable]
  have bound : start.place.capacity ≤ start.place.outputBytes.size := Nat.le_max_right _ _
  have writeConsumed {h : List (List Access)} : Owned start.place h ⟨.write, start.place.consumed, 8⟩ :=
    ownsWrite entry consumed ⟨Nat.le_refl _, Nat.le_refl _⟩
  have writePosition {h : List (List Access)} : Owned start.place h ⟨.write, start.place.output + 8#64, 8⟩ :=
    ownsWrite entry output (containsOffset (entry.mutableValid output) (by omega) (by decide))
  have writeLength {h : List (List Access)} : Owned start.place h ⟨.write, start.place.output + 16#64, 8⟩ :=
    ownsWrite entry output (containsOffset (entry.mutableValid output) (by omega) (by decide))
  unfold publishEvents
  repeat' scope_fixed_row
  all_goals first
    | exact OwnsRows.empty
    | apply ownsWrapperFetchAt entry <;> decide
    | exact writeConsumed
    | exact writePosition
    | exact writeLength
    | exact readStoredLocal entry (by decide) (by decide) saved.word48

theorem endLoopScope {start : Invocation} (entry : Entry start) (past : List (List Access))
    (capacity : 24 ≤ start.place.capacity) (saved : EntryWritten start.place past) :
    OwnsRows start.place past (endLoopEvents start.place) :=
  (gateScope entry past start.place.length).append (publishScope entry _ capacity (saved.extend _))

end Snappy.FrameUncompress.X86_64
