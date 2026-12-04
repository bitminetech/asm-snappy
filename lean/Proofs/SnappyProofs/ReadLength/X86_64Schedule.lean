import SnappyProofs.ReadLength.X86_64FetchedLoop

namespace Snappy.ReadLength.X86_64
open X86

@[simp] theorem loopEvents_take (base source : Val) (fuel offset : Nat) (bytes : List UInt8) :
    loopEvents base source fuel offset (bytes.take fuel) =
      loopEvents base source fuel offset bytes := by
  induction fuel generalizing offset bytes with
  | zero => rfl
  | succ fuel ih =>
    cases bytes with
    | nil => rfl
    | cons byte tail =>
      simp only [List.take_succ_cons, loopEvents, ih]

private theorem groupEvents_length (base source : Val) (offset shift : Nat) (byte : Option UInt8) :
    (groupEvents base source offset shift byte).length ≤ 16 := by
  cases byte with
  | none => simp [groupEvents, pureEvents]
  | some byte =>
    simp only [groupEvents, pureEvents, List.length_append, List.length_map]
    split <;> split <;> (try split) <;> simp

theorem loopEvents_length (base source : Val) (fuel offset : Nat) (bytes : List UInt8) :
    (loopEvents base source fuel offset bytes).length ≤ 16 * fuel := by
  induction fuel generalizing offset bytes with
  | zero => simp [loopEvents]
  | succ fuel ih =>
    cases bytes with
    | nil =>
      change (groupEvents base source offset (7 * offset) none).length ≤ 16 * (fuel + 1)
      have count := groupEvents_length base source offset (7 * offset) none
      omega
    | cons byte rest =>
      have group := groupEvents_length base source offset (7 * offset) (some byte)
      have remaining := ih (offset + 1) rest
      rw [loopEvents, List.length_append]
      split
      · simp only [List.length_nil]; omega
      · split
        · simp only [List.length_nil]; omega
        · omega

theorem invocationEvents_length (base desc data output stack : Val) (input : List UInt8) :
    (invocationEvents base desc data output stack input).length ≤ 89 := by
  have loops := loopEvents_length base data 5 0 input
  unfold invocationEvents
  simp only [List.length_append]
  have entryCount : (entryEvents base desc).length = 5 := rfl
  rw [entryCount]
  unfold epilogueEvents
  split <;> simp only [List.length_cons, List.length_nil] <;> omega

end Snappy.ReadLength.X86_64
