import EthLib.Networking.Snappy.Block

namespace Snappy.UncompressBlock

open EthLib.Networking.Snappy

/-- A copy can be split at any byte boundary in the imported decoder. The
second part reads from the output produced by the first part. -/
theorem copyBytes_split (output : ByteArray) (offset first second : Nat) :
    copyBytes output offset (first + second) =
      (copyBytes output offset first).bind (fun mid => copyBytes mid offset second) := by
  induction first generalizing output with
  | zero => simp [copyBytes, Except.bind]
  | succ first ih =>
    rw [Nat.succ_add]
    by_cases fits : max offset 1 ≤ output.size
    · simp only [copyBytes, fits, dite_true]
      exact ih _
    · simp [copyBytes, fits, Except.bind]

/-- The initialized output prefix only grows as a valid backward reference is
copied, including when its length exceeds the offset. -/
theorem copyBytes_exact_length (output : ByteArray) (offset length : Nat)
    (positive : 0 < offset) (initialized : offset ≤ output.size) :
    ∃ final, copyBytes output offset length = .ok final ∧ final.size = output.size + length := by
  induction length generalizing output with
  | zero => exact ⟨output, rfl, by simp⟩
  | succ length ih =>
    have fit : max offset 1 ≤ output.size := by omega
    let extended := output.push (output.get (output.size - max offset 1) (by omega))
    obtain ⟨final, decoded, size⟩ := ih extended (by simp only [extended, ByteArray.size_push]; omega)
    refine ⟨final, ?_, ?_⟩
    · simp only [copyBytes, fit, dite_true]
      change copyBytes extended offset length = .ok final
      exact decoded
    · simp only [extended, ByteArray.size_push] at size
      omega

/-- A transfer no wider than the offset reads a contiguous slice from the
already initialized output. This permits a wider machine load/store pair. -/
theorem copyBytes_chunk (output : ByteArray) (offset count : Nat)
    (positive : 0 < offset) (initialized : offset ≤ output.size) (fits : count ≤ offset) :
    copyBytes output offset count =
      .ok (output ++ output.extract (output.size - offset) (output.size - offset + count)) := by
  induction count with
  | zero => simp [copyBytes, ByteArray.extract_same]
  | succ count ih =>
    let first := output.size - offset
    let mid := output ++ output.extract first (first + count)
    have old := ih (by omega)
    have exactSize : mid.size = output.size + count := by
      simp only [mid, ByteArray.size_append, ByteArray.size_extract]
      dsimp only [first]
      omega
    have atOriginal : first + count < output.size := by dsimp only [first]; omega
    have permit : max offset 1 ≤ mid.size := by omega
    have referenceAt : mid.size - max offset 1 = first + count := by dsimp only [first]; omega
    have sameByte : mid.get (mid.size - max offset 1) (by omega) = output.get (first + count) atOriginal := by
      have indexWithin : mid.size - max offset 1 < output.size := by omega
      rw [show mid.get (mid.size - max offset 1) (by omega) =
          output.get (mid.size - max offset 1) indexWithin by
        exact ByteArray.getElem_append_left indexWithin]
      congr
    have extend :
        mid.push output[first + count] =
          output ++ output.extract first (first + (count + 1)) := by
      rw [← ByteArray.append_toByteArray_singleton, ByteArray.append_assoc]
      congr 1
      rw [← ByteArray.extract_add_one (a := output) (i := first + count) (by omega)]
      exact (ByteArray.extract_eq_extract_append_extract (first + count) (by omega) (by omega)).symm
    rw [copyBytes_split output offset count 1, old]
    change copyBytes mid offset 1 = _
    simp only [copyBytes, permit, dite_true]
    change Except.ok (mid.push (mid.get (mid.size - max offset 1) (by omega))) = _
    rw [sameByte]
    exact congrArg Except.ok extend

end Snappy.UncompressBlock
