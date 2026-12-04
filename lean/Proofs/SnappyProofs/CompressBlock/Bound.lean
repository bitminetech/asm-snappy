import EthLib.Networking.Proofs.Snappy.Encode
import SnappyReference.Block

namespace Snappy.CompressBlock

open EthLib.Networking.Snappy
open EthLib.Networking.Proofs.Snappy.Encode

private theorem length_copyElement (offset len : Nat) :
    (copyElement offset len).length ≤ 3 := by
  unfold copyElement
  split <;> simp [copyOne, copyTwo]

/-- Match splitting preserves the four-byte minimum, and each encoded
copy saves at least one byte. -/
theorem copies_save_byte (offset len : Nat) (out : ByteArray) (minimum : 4 ≤ len) :
    (emitCopies offset out len).size + 1 ≤ out.size + len := by
  induction len using Nat.strongRecOn generalizing out with
  | _ len ih =>
    rw [emitCopies]
    simp only [show len ≠ 0 by omega, ↓reduceIte]
    generalize eq : (if maxCopyLength + 4 ≤ len then maxCopyLength
      else if maxCopyLength < len then maxCopyLength - 4 else len) = n
    have splitLength : 4 ≤ n ∧ n ≤ len ∧ (len - n = 0 ∨ 4 ≤ len - n) := by
      subst eq
      simp only [maxCopyLength]
      grind
    have copySize := length_copyElement offset n
    have grown : (out ++ ⟨(copyElement offset n).toArray⟩).size =
        out.size + (copyElement offset n).length := by
      rw [ByteArray.size_append]
      simp only [ByteArray.size, List.size_toArray]
    rcases splitLength.2.2 with last | again
    · rw [last, emitCopies, ite_eq_left rfl, grown]
      omega
    · have rest := ih (len - n) (by omega) (out ++ ⟨(copyElement offset n).toArray⟩) again
      rw [grown] at rest
      omega

theorem literal_overhead (out src : ByteArray) {lo hi : Nat} (inRange : hi ≤ src.size) :
    6 * (emitLiteral out src lo hi).size ≤ 6 * out.size + 7 * (hi - lo) + 6 := by
  have headerBound : 6 * (literalHeader (hi - lo)).length ≤ (hi - lo) + 6 := by
    unfold literalHeader
    split
    · simp
    · rename_i long
      have width : literalLengthBytes (hi - lo - 1) ≤ 4 := by
        unfold literalLengthBytes
        split <;> (try split) <;> (try split) <;> omega
      simp
      omega
  unfold emitLiteral
  split
  · rw [ByteArray.copySlice_eq_append]
    simp only [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_data]
    have sz : (⟨(literalHeader (hi - lo)).toArray⟩ : ByteArray).size =
        (literalHeader (hi - lo)).length := by simp only [ByteArray.size, List.size_toArray]
    rw [sz]
    omega
  · omega

/-- A literal followed by a confirmed match preserves the loop's
scaled output-size invariant. -/
theorem literal_copies_bound (out input : ByteArray) (lo hi offset len : Nat)
    (inRange : hi ≤ input.size) (minimum : 4 ≤ len) :
    6 * (emitCopies offset (emitLiteral out input lo hi) len).size ≤
      6 * out.size + 7 * (hi - lo + len) := by
  have literal := literal_overhead out input (lo := lo) inRange
  have copies := copies_save_byte offset len (emitLiteral out input lo hi) minimum
  omega

theorem final_literal_bound (out input : ByteArray) (lo : Nat) (range : lo ≤ input.size)
    (prefixSize : 6 * out.size ≤ 7 * lo) :
    (emitLiteral out input lo input.size).size ≤ SnappyReference.blockBound input.size := by
  have final := literal_overhead out input (lo := lo) (hi := input.size) (Nat.le_refl _)
  unfold SnappyReference.blockBound
  omega

theorem literal_overhead_fifteen (out src : ByteArray) {lo hi : Nat} (inRange : hi ≤ src.size) :
    15 * (emitLiteral out src lo hi).size ≤ 15 * out.size + 16 * (hi - lo) + 15 := by
  have headerBound : 15 * (literalHeader (hi - lo)).length ≤ (hi - lo) + 15 := by
    unfold literalHeader
    split
    · simp
    · rename_i long
      have width : literalLengthBytes (hi - lo - 1) ≤ 4 := by
        unfold literalLengthBytes
        split <;> (try split) <;> (try split) <;> omega
      simp
      omega
  unfold emitLiteral
  split
  · rw [ByteArray.copySlice_eq_append]
    simp only [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_data]
    have sz : (⟨(literalHeader (hi - lo)).toArray⟩ : ByteArray).size =
        (literalHeader (hi - lo)).length := by simp only [ByteArray.size, List.size_toArray]
    rw [sz]
    omega
  · omega

theorem copy_round_fifteen (out input : ByteArray) (lo hi offset len : Nat)
    (inRange : hi ≤ input.size) (minimum : 4 ≤ len) :
    15 * (emitCopies offset (emitLiteral out input lo hi) len).size ≤
      15 * out.size + 16 * (hi - lo + len) := by
  have literal := literal_overhead_fifteen out input (lo := lo) inRange
  have copies := copies_save_byte offset len (emitLiteral out input lo hi) minimum
  omega

theorem final_chunk_size (out input : ByteArray) (lo : Nat)
    (inside : lo ≤ input.size) (budget : 15 * out.size ≤ 16 * lo) :
    (emitLiteral out input lo input.size).size ≤ input.size + input.size / 15 + 1 := by
  have literal := literal_overhead_fifteen out input (lo := lo) (hi := input.size) (Nat.le_refl _)
  omega

end Snappy.CompressBlock
