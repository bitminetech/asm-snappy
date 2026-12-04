import SnappyProofs.UncompressBlock.ARM64ElementReference
import SnappyProofs.UncompressBlock.ARM64PreludeMetadata
import SnappyProofs.UncompressBlock.EthLibMetadata

namespace Snappy.UncompressBlock.ARM64

open Arm64

def HeaderObservation.words (header : Snappy.UncompressBlock.HeaderObservation) : List Address :=
  BitVec.ofNat 64 header.tag.toNat :: header.fields.map (BitVec.ofNat 64)

def decodeWords (initial : State) (consumed produced fuel : Nat) : List Address :=
  (encodingMetadata (outputSize initial) ((sourceBytes initial).drop consumed) produced fuel).flatMap
    HeaderObservation.words

theorem decodeWords_end {initial : State} {consumed produced fuel : Nat}
    (exhausted : consumed = sourceSize initial) :
    decodeWords initial consumed produced fuel = [] := by
  have empty : (sourceBytes initial).drop consumed = [] := List.drop_eq_nil_of_le (by simp [sourceBytes, exhausted])
  cases fuel <;> simp [decodeWords, empty, encodingMetadata]

private theorem byte_word (byte : UInt8) : BitVec.ofNat 64 byte.toNat = byte.toBitVec.zeroExtend 64 :=
  BitVec.ofNat_toNat 64 byte.toBitVec

private theorem element_header_words {initial : State} {consumed produced : Nat}
    (available : consumed < sourceSize initial) :
    let rest := (sourceBytes initial).drop (consumed + 1)
    HeaderObservation.words
      (observeHeader (outputSize initial) produced (UInt8.ofBitVec (streamTag initial consumed)) rest) =
      elementWords initial consumed := by
  let tag := streamTag initial consumed
  let rest := (sourceBytes initial).drop (consumed + 1)
  have restSize : rest.length = sourceSize initial - (consumed + 1) := by
    simp [rest, sourceBytes]
  have memory : (UInt8.ofBitVec tag).toNat = tag.toNat := rfl
  have tagWord := byte_word (UInt8.ofBitVec tag)
  have width (n : Nat) : (n ≤ rest.length) ↔ consumed + 1 + n ≤ sourceSize initial := by
    rw [restSize]
    omega
  change HeaderObservation.words (observeHeader (outputSize initial) produced (UInt8.ofBitVec tag) rest) =
    elementWords initial consumed
  unfold observeHeader elementWords
  simp only [show streamTag initial consumed = tag from rfl, memory]
  by_cases literal : tag.toNat % 4 = 0
  · simp only [literal, ite_true]
    by_cases short : tag.toNat / 4 < 60
    · simp only [short, ite_true, HeaderObservation.words, List.map_nil, tagWord]
    · simp only [short, ite_false]
      let count := tag.toNat / 4 - 59
      change HeaderObservation.words (if count ≤ rest.length then
        ⟨UInt8.ofBitVec tag, (rest.take count).map UInt8.toNat,
          Snappy.UncompressBlock.observeLiteral (outputSize initial) produced (rest.drop count) count
            (fieldValue rest count + 1)⟩ else ⟨UInt8.ofBitVec tag, [], none⟩) =
        tag.zeroExtend 64 :: longHeaderWords initial (consumed + 1) count
      by_cases fits : consumed + 1 + count ≤ sourceSize initial
      · rw [ite_eq_left ((width count).mpr fits), longHeaderWords, ite_eq_left fits]
        simp only [HeaderObservation.words, List.map_map, metadataSlice, tagWord]
        congr 1
        apply List.map_congr_left
        intro byte _
        exact byte_word byte
      · rw [ite_eq_right (fun h => fits ((width count).mp h)), longHeaderWords, ite_eq_right fits]
        simp [HeaderObservation.words]
  · simp only [literal, ite_false]
    let count := copyFieldBytes tag
    have pureCount : copyWidth tag.toNat = count := rfl
    rw [pureCount]
    change _ = tag.zeroExtend 64 :: copyHeaderWords initial (consumed + 1) count
    by_cases fits : consumed + 1 + count ≤ sourceSize initial
    · rw [ite_eq_left ((width count).mpr fits), copyHeaderWords, ite_eq_left fits]
      simp only [HeaderObservation.words, List.map_cons, List.map_nil, tagWord]
      rfl
    · rw [ite_eq_right (fun h => fits ((width count).mp h)), copyHeaderWords, ite_eq_right fits]
      simp only [HeaderObservation.words, List.map_nil, tagWord]

theorem decodeWords_cons {initial : State} {consumed fuel : Nat} {produced : ByteArray}
    (available : consumed < sourceSize initial) :
    decodeWords initial consumed produced.size (fuel + 1) =
      elementWords initial consumed ++
        ((elementAction initial consumed produced).map (fun next =>
          decodeWords initial next.1 next.2.size fuel)).getD [] := by
  let tag := UInt8.ofBitVec (streamTag initial consumed)
  let rest := (sourceBytes initial).drop (consumed + 1)
  let observation := observeHeader (outputSize initial) produced.size tag rest
  have next := observeHeader_matches (outputSize initial) produced tag rest
  have step := element_coordinates (produced := produced) available
  have headWords := element_header_words (initial := initial) (consumed := consumed) (produced := produced.size) available
  change HeaderObservation.words observation = elementWords initial consumed at headWords
  unfold decodeWords
  rw [source_tag_cons available, encodingMetadata]
  change HeaderObservation.words observation ++
    (match observation.next with
     | none => []
     | some (advance, outSize) => encodingMetadata (outputSize initial) (rest.drop advance) outSize fuel).flatMap
       HeaderObservation.words = _
  rw [headWords, step]
  cases action : relativeElement (outputSize initial) tag rest produced with
  | none =>
    have stopped : observation.next = none := next.symm.trans (by rw [action]; rfl)
    rw [stopped]
    rfl
  | some result =>
    have advanced : observation.next = some (result.1, result.2.size) := next.symm.trans (by rw [action]; rfl)
    rw [advanced]
    simp [rest, List.drop_drop, Nat.add_comm]

/-- The public encoding is a source-level projection, independent of the
actual machine path and of the initial destination contents. -/
def publicEncoding (initial : State) : List Snappy.UncompressBlock.HeaderObservation :=
  encodingMetadata (outputSize initial) (sourceBytes initial) 0 (sourceSize initial)

theorem initial_words_from_publicEncoding (initial : State) :
    decodeWords initial 0 0 (sourceSize initial) = (publicEncoding initial).flatMap HeaderObservation.words := by
  simp [decodeWords, publicEncoding]

end Snappy.UncompressBlock.ARM64
