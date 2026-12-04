import SnappyProofs.FrameCompress.ARM64TraceBridge
import SnappyProofs.FrameCompress.ARM64Refusal

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access AccessKind)

def fetchCount (events : List Access) : Nat :=
  events.countP (fun event => event.kind == .fetch)

private theorem operation_fetchCount (s : State) (op : Instr) :
    fetchCount (instructionAccess s op) = 1 := by
  cases op <;> rfl

theorem LocalPath.retires {base : Addr} {s t : State} {steps : Nat} {events : List Access}
    (path : LocalPath base steps events s t) : fetchCount events = steps := by
  induction path with
  | done => rfl
  | @next before _ n trace op _ _ _ _ _ _ ih =>
    have additive (left right : List Access) :
        fetchCount (left ++ right) = fetchCount left + fetchCount right := by
      simp [fetchCount, List.countP_append]
    rw [additive, operation_fetchCount, ih, Nat.add_comm]

theorem completed_refusal_schedule {s t : Invocation} {steps : Nat} {events : List Access}
    (entry : CallEntry s) (small : capacityRefused s) (run : completed s t steps events) :
    events = Schedule.prefix s ++ [Schedule.fetch s.place.code 448] ++
      Schedule.epilogue s.place.code (stackFloor s.cpu) ∧ steps = fetchCount events ∧
      t.cpu.readReg64 .x0 = 1 := by
  obtain ⟨finish, n, path, _, refusal⟩ := replay_refusal_observed entry.1 small
  have machine : MachinePath s.place.code n _ s.cpu finish := .wrapper path
  have counted : Counted s.place.code (eligible s) s.cpu finish n _ := machine.counted
  have completed := counted.complete refusal.returnAddress entry.1.link_not_eligible
    (counted.nonzero_at_continuation entry.1 refusal.returnAddress)
  obtain ⟨final, count, trace⟩ := run.2.deterministic completed
  exact ⟨trace, by rw [trace, count, path.retires], final.symm ▸ refusal.status⟩

theorem refused_public {s t a b : Invocation} {n m : Nat} {xs ys : List Access}
    (left : CallEntry s) (right : CallEntry t) (same : publicEq s t) (small : capacityRefused s)
    (runLeft : completed s a n xs) (runRight : completed t b m ys) :
    n = m ∧ xs = ys ∧ sameOutcome a b := by
  obtain ⟨place, sp, _⟩ := same
  have refused : capacityRefused t := by simpa only [capacityRefused, ← place] using small
  obtain ⟨traceL, nL, statusL⟩ := completed_refusal_schedule left small runLeft
  obtain ⟨traceR, nR, statusR⟩ := completed_refusal_schedule right refused runRight
  have eqTrace : xs = ys := by
    rw [traceL, traceR]
    simp only [Schedule.prefix, ← place, stackFloor, sp]
  exact ⟨nL.trans (congrArg fetchCount eqTrace |>.trans nR.symm), eqTrace,
    statusL.trans statusR.symm, by simp [statusL]⟩

end Snappy.FrameCompress.ARM64
