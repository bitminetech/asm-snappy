import SnappyProofs.FrameCompress.EthLibEncoding

namespace Snappy.FrameCompress

open EthLib.Networking.Snappy

/-- Each native block is a canonical length header followed by any valid
EthLib block element encoding of the bytes in that block. -/
structure BlockEncoding (bytes block : List UInt8) : Prop where
  preamble : ∃ elements, readPreamble block = .ok (bytes.length, elements)
  reference : decompressList block = .ok bytes

inductive EncodedChunks : List UInt8 → List UInt8 → Nat → Prop where
  | empty : EncodedChunks [] [] 0
  | chunk {input data rawTail block framedTail : List UInt8} {count : Nat}
      (split : input = data ++ rawTail)
      (nonempty : 0 < data.length)
      (limited : data.length = min input.length maxChunkLength)
      (encoded : BlockEncoding data block)
      (tail : EncodedChunks rawTail framedTail count) :
    EncodedChunks input (selectedChunk data block ++ framedTail) (count + 1)

private theorem selected_minimum (data block : List UInt8) :
    8 ≤ (selectedChunk data block).length := by
  unfold selectedChunk
  split <;> simp [rawChunk, encodedChunk, wrapChunk] <;> omega

theorem EncodedChunks.fuel {input framed : List UInt8} {count : Nat}
    (chunks : EncodedChunks input framed count) : count ≤ framed.length := by
  induction chunks with
  | empty => simp
  | @chunk input data rawTail block framedTail count _ _ _ _ _ ih =>
    have first := selected_minimum data block
    rw [List.length_append]
    omega

theorem EncodedChunks.decode {input framed : List UInt8} {count fuel : Nat}
    (chunks : EncodedChunks input framed count) (enough : count ≤ fuel) :
    decodeChunks framed fuel = .ok input := by
  induction chunks generalizing fuel with
  | empty => simp [decodeChunks]
  | @chunk input data rawTail block framedTail count split nonempty limited correct _ ih =>
    have sized : data.length ≤ maxChunkLength := limited ▸ Nat.min_le_right _ _
    have first := selected_read data block framedTail sized correct.preamble correct.reference
    have positive := selected_minimum data block
    cases fuel with
    | zero => omega
    | succ restFuel =>
      have rest := ih (by omega : count ≤ restFuel)
      cases chosen : selectedChunk data block with
      | nil => simp [chosen] at positive
      | cons type bytes =>
        rw [chosen] at first
        rw [List.cons_append] at first
        simp only [List.cons_append, decodeChunks, first, Bind.bind, Except.bind]
        rw [rest, split]
        rfl

private theorem chunk_count_recurrence {input count : Nat} (positive : 0 < input)
    (tile : count = min input maxChunkLength) :
    SnappyReference.frameDataChunkCount input = SnappyReference.frameDataChunkCount (input - count) + 1 := by
  change count = min input 65536 at tile
  change (input + 65536 - 1) / 65536 = ((input - count) + 65536 - 1) / 65536 + 1
  by_cases small : input ≤ 65536
  · rw [Nat.min_eq_left small] at tile
    omega
  · rw [Nat.min_eq_right (by omega : 65536 ≤ input)] at tile
    omega

theorem EncodedChunks.count {input framed : List UInt8} {count : Nat}
    (chunks : EncodedChunks input framed count) : count = SnappyReference.frameDataChunkCount input.length := by
  induction chunks with
  | empty => rfl
  | @chunk input data rawTail block framedTail count split nonempty limited correct _ ih =>
    have splitCount : input.length = data.length + rawTail.length := by rw [split, List.length_append]
    have nextWidth : rawTail.length = input.length - data.length := by omega
    have inputPositive : input.length > 0 := by omega
    rw [chunk_count_recurrence inputPositive limited, ← nextWidth, ← ih]

theorem EncodedChunks.bound {input framed : List UInt8} {count : Nat}
    (chunks : EncodedChunks input framed count) : framed.length ≤ input.length + 8 * count := by
  induction chunks with
  | empty => simp
  | @chunk input data rawTail block framedTail count split _ _ _ _ ih =>
    have first := selected_length data block
    rw [split, List.length_append, List.length_append]
    omega

theorem EncodedChunks.frame_encoding {input framed : List UInt8} {count : Nat}
    (chunks : EncodedChunks input framed count) :
    SnappyReference.frameEncoding input.toByteArray (streamIdentifier ++ framed).toByteArray := by
  refine ⟨?_, ?_⟩
  · have length := chunks.bound
    rw [chunks.count] at length
    unfold SnappyReference.frameBound
    simp only [List.size_toByteArray, List.length_append]
    omega
  · have first := stream_id_read framed
    have enough : count ≤ (streamIdentifier ++ framed).length - 1 := by
      have len := chunks.fuel
      simp only [List.length_append, show streamIdentifier.length = 10 by decide]
      omega
    have tail := chunks.decode enough
    unfold decodeFrames
    rw [List.toList_data_toByteArray]
    have form : streamIdentifier ++ framed = streamIdentifierType :: (streamIdentifier.drop 1 ++ framed) := rfl
    change (decodeFramesList (streamIdentifier ++ framed)).map _ = _
    unfold decodeFramesList
    rw [form]
    simp only [beq_self_eq_true, ite_true]
    unfold decodeChunks
    -- The stream identifier is always the first retired chunk.
    change ((do
      let (out, rest) ← readChunk (streamIdentifier ++ framed)
      (decodeChunks rest ((streamIdentifier ++ framed).length - 1)).map (out ++ ·)) : Except FrameError (List UInt8)).map _ = _
    rw [first]
    have tail' : decodeChunks framed (streamIdentifier.length + framed.length - 1) = Except.ok input := by
      simpa only [List.length_append] using tail
    simp only [Bind.bind, Except.bind, List.nil_append, List.length_append, tail', Except.map]
    congr
    exact List.toList_data_toByteArray.symm

end Snappy.FrameCompress
