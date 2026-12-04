import SnappyProofs.ReadLength
import SnappyReference.Block

namespace Snappy.Uncompress

open EthLib.Networking.Snappy

/-- Span transformation performed by the wrapper after the checked reader.
The decoder receives precisely the suffix following the preamble. -/
def throughCallees (input : ByteArray) (capacity : Nat) : Except SnappyReference.Refusal ByteArray :=
  match SnappyReference.readLength input.toList with
  | none => .error .corrupt
  | some (declared, consumed) =>
    if capacity < SnappyReference.byteListHeaderSize + declared then .error .bufferTooSmall
    else SnappyReference.uncompressBlock (input.toList.drop consumed) declared

private theorem preamble_suffix {input rest : List UInt8} {declared : Nat}
    (parsed : readPreamble input = .ok (declared, rest)) :
    input.drop (input.length - rest.length) = rest := by
  dsimp only [readPreamble] at parsed
  split at parsed
  next valid =>
    split at parsed
    · cases parsed
    · injection parsed with pair
      have suffix := congrArg Prod.snd pair
      dsimp only at suffix
      rw [← suffix, List.length_drop]
      have window := List.length_take (l := input) (i := preambleMaxLength)
      have fit : (input.take preambleMaxLength).findIdx
          (·.toNat < EthLib.Networking.Encoding.Varint.continuation) + 1 ≤ input.length := by
          omega
      rw [Nat.sub_sub_self fit]
  next =>
    split at parsed <;> cases parsed

theorem through_callees_matches_reference (input : ByteArray) (capacity : Nat) :
    throughCallees input capacity = SnappyReference.uncompress input capacity := by
  unfold throughCallees SnappyReference.readLength SnappyReference.uncompress
  cases parsed : readPreamble input.toList with
  | error e => rfl
  | ok result =>
    obtain ⟨declared, rest⟩ := result
    simp only [Except.toOption, Option.map_some, Except.mapError, bind, Except.bind]
    rw [preamble_suffix parsed]

theorem block_result_length {input : List UInt8} {declared : Nat} {output : ByteArray}
    (decoded : SnappyReference.uncompressBlock input declared = .ok output) :
    output.size = declared := by
  unfold SnappyReference.uncompressBlock at decoded
  cases found : EthLib.Networking.Snappy.decompressElements declared input ByteArray.empty input.length with
  | error failure => simp [found, Except.mapError, bind, Except.bind] at decoded
  | ok bytes =>
    simp only [found, Except.mapError, bind, Except.bind] at decoded
    by_cases size : bytes.size = declared
    · simp [size] at decoded
      exact decoded.symm ▸ size
    · simp [size] at decoded

end Snappy.Uncompress
