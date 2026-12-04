import SnappyProofs.Compress.ARM64Path

namespace Snappy.Compress.ARM64

open Arm64

def accessIsFetch (a : Access) : Bool := decide (a.kind = .fetch)

theorem instructionAccess.fetch_count (s : State) (instruction : Instr) :
    ((instructionAccess s instruction).filter accessIsFetch).length = 1 := by
  cases instruction <;> simp [instructionAccess, accessIsFetch]

theorem ActualPath.fetch_count {base : Addr} {n : Nat} {trace : List Access} {s t : State}
    (steps : ActualPath base n trace s t) : (trace.filter accessIsFetch).length = n := by
  induction steps with
  | stop => rfl
  | step _ _ _ _ ih =>
    rw [List.filter_append, List.length_append, instructionAccess.fetch_count, ih, Nat.add_comm]

theorem WrapperSteps.count_eq {b c : Addr} {s t u v : State} {n m : Nat} {x y : List Access}
    (left : WrapperSteps b n x s t) (right : WrapperSteps c m y u v) (trace : x = y) : n = m :=
  ((wrapper_path left).fetch_count.symm.trans
    (congrArg (fun trace : List Access => (trace.filter accessIsFetch).length) trace)).trans
    (wrapper_path right).fetch_count

end Snappy.Compress.ARM64
