import SnappyProofs.FrameUncompress.X86_64EnvelopeScopes
import SnappyProofs.FrameUncompress.X86_64FixedScopes
import SnappyProofs.FrameUncompress.X86_64NonDataPublic

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)
open EthLib.Networking.Snappy (streamIdentifier)

local macro "scope_iteration_row" : tactic =>
  `(tactic| (apply OwnsRows.step <;>
    try (intro access present; simp [fetchEvent] at present;
         (first | subst access | (rcases present with equal | equal <;> subst access)))))

theorem dataGateScope {start : Invocation} (entry : Entry start) (past : List (List Access))
    (gate : DataGate) : OwnsRows start.place past (gate.events start.place) := by
  have row {history} (offset length : Nat) (fits : offset + length ≤ 567) (positive : 0 < length) :
      ∀ a ∈ fetchEvent start.place.code offset length, Owned start.place history a := by
    intro a h
    simp only [fetchEvent, List.mem_singleton] at h
    subst a
    exact ownsWrapperFetch entry fits positive
  exact .step (row _ _ (by cases gate <;> decide) (by cases gate <;> decide))
    (.step (row _ _ (by cases gate <;> decide) (by decide)) .empty)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem identifierScope {start : Invocation} (entry : Entry start) (past : List (List Access))
    {used width : Nat} (fits : used + 4 + width ≤ start.place.bytes.size) :
    OwnsRows start.place past (identifierPublicRows start.place used width) := by
  unfold identifierPublicRows
  by_cases six : width = 6
  · simp only [six, ite_true, List.cons_append, List.nil_append]
    have header {history} : Owned start.place history
        ⟨.read, start.place.data + BitVec.ofNat 64 (used + 4), 4⟩ :=
      ownsBorrowedRead entry (by simp [Placement.borrowed]) (inputPartContains entry (by omega))
    have tail {history} : Owned start.place history
        ⟨.read, start.place.data + BitVec.ofNat 64 (used + 4) + 4#64, 2⟩ := by
      have shift : start.place.data + BitVec.ofNat 64 (used + 4) + 4#64 =
          start.place.data + BitVec.ofNat 64 ((used + 4) + 4) := by
        rw [BitVec.ofNat_add (used + 4) 4, ← BitVec.add_assoc]
      rw [shift]
      exact ownsBorrowedRead entry (by simp [Placement.borrowed]) (inputPartContains entry (by omega))
    by_cases magic : payloadChecksum start.place (used + 4) = 0x50614e73#32 <;>
      simp only [magic, ite_true, ite_false]
    all_goals repeat' scope_iteration_row
    all_goals first
      | exact OwnsRows.empty
      | exact header
      | exact tail
      | apply ownsWrapperFetchAt entry <;> decide
  · simp only [six, ite_false, List.append_nil]
    repeat' scope_iteration_row
    all_goals first | exact OwnsRows.empty | apply ownsWrapperFetchAt entry <;> decide

theorem nonDataScope {start : Invocation} (entry : Entry start) (past : List (List Access))
    {used width : Nat} {tag : UInt8} {trace : List (List Access)}
    (written : LocalWordWritten start.place 56 past) (fits : used + 4 + width ≤ start.place.bytes.size)
    (plan : NonDataSchedule start tag used width trace) : OwnsRows start.place past trace := by
  unfold NonDataSchedule at plan
  rw [plan]
  by_cases stream : tag.toNat = 255
  · rw [ite_eq_left stream]
    apply OwnsRows.append (identifierScope entry past fits)
    by_cases magic : inputPart start.place (used + 4) width = streamIdentifier.drop 4
    · rw [ite_eq_left magic]
      exact advanceChunkScope entry _ (written.extend _)
    · rw [ite_eq_right magic]
      exact refusalScope entry _ .identifier
  · rw [ite_eq_right stream]
    exact advanceChunkScope entry _ written

end Snappy.FrameUncompress.X86_64
