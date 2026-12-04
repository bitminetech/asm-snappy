import SnappyProofs.Compress.ARM64Elements
import SnappyReference.Block

namespace Snappy.Compress

open EthLib.Networking.Snappy
open EthLib.Networking.Proofs.Snappy.Block
open EthLib.Networking.Encoding.Varint

/-- Every chunk's standalone element encoding is retained in the order
in which it was written by the wrapper. -/
inductive Chunks : ByteArray → List UInt8 → Prop where
  | nil : Chunks ByteArray.empty []
  | cons {input elements rest : ByteArray} {suffix : List UInt8} :
      SnappyReference.blockElementsEncoding input elements →
      Chunks rest suffix →
      Chunks (input ++ rest) (elements.toList ++ suffix)

theorem Chunks.append {left right : ByteArray} {l r : List UInt8}
    (first : Chunks left l) (second : Chunks right r) :
    Chunks (left ++ right) (l ++ r) := by
  induction first with
  | nil => simpa using second
  | cons block rest ih => simpa only [ByteArray.append_assoc, List.append_assoc] using Chunks.cons block ih

theorem Chunks.snoc {left chunk elements : ByteArray} {encodedPrefix : List UInt8}
    (prior : Chunks left encodedPrefix) (block : SnappyReference.blockElementsEncoding chunk elements) :
    Chunks (left ++ chunk) (encodedPrefix ++ elements.toList) :=
  prior.append (by simpa using Chunks.cons block Chunks.nil)

private theorem elements_of_block {input elements : ByteArray}
    (block : SnappyReference.blockElementsEncoding input elements) :
    (decompressElements input.size elements.toList ByteArray.empty elements.toList.length).toOption =
      some input := by
  have decoded := block.2
  unfold SnappyReference.uncompressBlock at decoded
  cases run : decompressElements input.size elements.toList ByteArray.empty elements.toList.length with
  | error e => simp [run, Except.mapError, Bind.bind, Except.bind] at decoded
  | ok output =>
    simp only [run, Except.mapError, Bind.bind, Except.bind] at decoded
    split at decoded
    · cases decoded
      rfl
    · contradiction

theorem Chunks.replay {input : ByteArray} {stream : List UInt8} (encoded : Chunks input stream)
    (previous : ByteArray) (declared : Nat) (room : previous.size + input.size ≤ declared) :
    (decompressElements declared stream previous stream.length).toOption = some (previous ++ input) := by
  induction encoded generalizing previous with
  | nil => simp [decompressElements, Except.toOption]
  | @cons chunk elements rest suffix block more ih =>
    have firstRoom : previous.size + chunk.size ≤ declared := by
      rw [ByteArray.size_append] at room
      omega
    have remainingRoom : (previous ++ chunk).size + rest.size ≤ declared := by
      rw [ByteArray.size_append]
      rw [ByteArray.size_append] at room
      omega
    have extended := replay_elements_prefix (out := ByteArray.empty) (suffix := suffix)
      (globalFuel := (elements.toList ++ suffix).length) previous firstRoom
      (by simp [List.length_append]) (elements_of_block block)
    rw [ByteArray.append_empty] at extended
    rw [extended, ih (previous ++ chunk) remainingRoom, ByteArray.append_assoc]

theorem Chunks.whole {input : ByteArray} {stream : List UInt8} (encoded : Chunks input stream)
    (fits : input.size ≤ maxUncompressedLength) :
    decompressToArray (encodeAux input.size preambleMaxLength ++ stream) = .ok input := by
  have success := encoded.replay ByteArray.empty input.size (by simp)
  have exactResult : decompressElements input.size stream ByteArray.empty stream.length = .ok input := by
    cases equation : decompressElements input.size stream ByteArray.empty stream.length with
    | error e => simp [equation, Except.toOption] at success
    | ok result =>
      simp [equation, Except.toOption] at success
      simp [success]
  simp [decompressToArray, readPreamble_encode stream fits, exactResult]

end Snappy.Compress
