import SnappyReference.Block

namespace SnappyProofs.BlockReference

open EthLib.Networking.Snappy SnappyReference

/-- With enough output capacity, the ABI adapter preserves the imported decoder result. -/
theorem uncompress_agrees (input : ByteArray) (capacity : Nat)
    (enough : ∀ declared payload, readPreamble input.toList = .ok (declared, payload) →
      byteListHeaderSize + declared ≤ capacity) :
    uncompress input capacity = (decompress input).mapError (fun _ => .corrupt) := by
  unfold uncompress decompress decompressToArray
  cases read : readPreamble input.toList with
  | error refusal => rfl
  | ok result =>
    obtain ⟨declared, payload⟩ := result
    have sufficient := Nat.not_lt.mpr (enough declared payload read)
    change (if capacity < byteListHeaderSize + declared then .error .bufferTooSmall
      else uncompressBlock payload declared) = _
    simp only [sufficient, ite_false, uncompressBlock]
    cases decoded : decompressElements declared payload ByteArray.empty payload.length with
    | error refusal => rfl
    | ok bytes =>
      change (if bytes.size == declared then Except.ok bytes else Except.error Refusal.corrupt) = _
      by_cases size : bytes.size == declared <;> simp [size, Except.mapError]

end SnappyProofs.BlockReference
