import SnappyProofs.CompressBlock.ARM64Trace

namespace Snappy.CompressBlock.ARM64

open Arm64

def Access.isFetch : Access → Bool
  | .fetch _ => true
  | _ => false

def Access.isRetire : Access → Bool
  | .retire _ => true
  | _ => false

private theorem fetch_count (before after : State) (op : Instr) :
    (observation before after op).countP Access.isFetch = 1 := by
  cases op <;> simp [observation, dataAccess, List.countP_cons, Access.isFetch]

private theorem retire_count (before after : State) (op : Instr) :
    (observation before after op).countP Access.isRetire = 1 := by
  cases op <;> simp [observation, dataAccess, List.countP_cons, Access.isRetire]

private theorem access_count (before after : State) (op : Instr) :
    (observation before after op).length ≤ 4 := by
  cases op <;> simp [observation, dataAccess]

/-- The trace records one fetch and one retirement for every executed
instruction, with at most two intervening architected data accesses. -/
theorem Invocation.traceSize {base : Addr} {s t : State} {count : Nat} {trace : List Access}
    (run : Invocation base s t count trace) :
    trace.countP Access.isFetch = count ∧
    trace.countP Access.isRetire = count ∧
    trace.length ≤ 4 * count := by
  induction run with
  | returned last =>
    exact ⟨fetch_count _ _ _, retire_count _ _ _, access_count _ _ _⟩
  | @executed before middle final op count trace first _ _ tail =>
    rcases tail with ⟨fetches, retires, length⟩
    rw [List.countP_append, List.countP_append, List.length_append, fetch_count, retire_count, fetches, retires]
    have size := access_count before middle op
    exact ⟨by omega, by omega, by omega⟩

end Snappy.CompressBlock.ARM64
