import SnappyProofs.ReadLength
import SnappyModels.ReadLengthARM64Schedule

namespace Snappy.ReadLength

private theorem value_take (fuel value : Nat) (input : List UInt8) :
    (scan fuel value (input.take fuel)).map Prod.fst = (scan fuel value input).map Prod.fst := by
  induction fuel generalizing value input with
  | zero => rfl
  | succ fuel ih =>
    cases input with
    | nil => rfl
    | cons byte rest =>
      simp only [List.take_succ_cons, scan]
      split
      · rfl
      · split
        · rfl
        · exact ih _ rest

private theorem count_take (fuel : Nat) (input : List UInt8) :
    readCount fuel (input.take fuel) = readCount fuel input := by
  induction fuel generalizing input with
  | zero => rfl
  | succ fuel ih =>
    cases input with
    | nil => rfl
    | cons byte rest =>
      simp only [List.take_succ_cons, readCount]
      split
      · rfl
      · exact congrArg (1 + ·) (ih rest)

private theorem scanConsumed (fuel value : Nat) (input : List UInt8) :
    (scan fuel value input).map (fun pair => (pair.1, input.length - pair.2.length)) =
    ((scan fuel value input).map Prod.fst).map (fun n => (n, readCount fuel input)) := by
  cases result : scan fuel value input with
  | none => rfl
  | some pair =>
    obtain ⟨n, remaining⟩ := pair
    obtain ⟨suffix, _⟩ := scan_some_suffix result
    have ⟨_, inside⟩ := readCount_bounds fuel input
    simp only [Option.map_some]
    rw [suffix, List.length_drop, Nat.sub_sub_self inside]

/-- The length reader's only input-dependent observation is determined by
the first five bytes, including for malformed or truncated headers. -/
theorem reference_take_five (input : List UInt8) :
    SnappyReference.readLength (input.take 5) = SnappyReference.readLength input := by
  rw [← scan_result, ← scan_result, scanConsumed, scanConsumed, value_take, count_take]

namespace ARM64

/-- Instructions and addresses read by the preamble loop depend only on the
available header prefix. No byte beyond the group's fuel influences a branch. -/
theorem loopSchedule_take (base stack source : Addr) (fuel offset : Nat) (input : List UInt8) :
    loopSchedule base stack source fuel offset (input.take fuel) =
      loopSchedule base stack source fuel offset input := by
  induction fuel generalizing offset input with
  | zero => rfl
  | succ fuel ih =>
    cases input with
    | nil => rfl
    | cons byte rest =>
      simp only [List.take_succ_cons, loopSchedule]
      rw [ih]

end ARM64
end Snappy.ReadLength
