import SnappyReference.Frame

namespace Snappy.FrameUncompress

open EthLib.Networking.Snappy SnappyReference

theorem remainingPreamble {input payload : List UInt8} {declared : Nat}
    (header : readPreamble input = .ok (declared, payload)) :
    payload = input.drop (input.length - payload.length) := by
  let window := input.take preambleMaxLength
  let last := window.findIdx (·.toNat < EthLib.Networking.Encoding.Varint.continuation)
  let length := EthLib.Networking.Encoding.Varint.valueOf (input.take (last + 1))
  change (if last < window.length then
    if maxUncompressedLength < length then .error (.preambleTooLarge length)
    else .ok (length, input.drop (last + 1))
    else if preambleMaxLength < input.length then .error .preambleTooLong
    else .error .preambleTruncated) = (Except.ok (declared, payload) :
      Except SnappyError (Nat × List UInt8)) at header
  by_cases found : last < window.length
  · rw [ite_eq_left found] at header
    by_cases large : maxUncompressedLength < length
    · rw [ite_eq_left large] at header
      contradiction
    · rw [ite_eq_right large] at header
      have rest := congrArg Prod.snd (Except.ok.inj header)
      change input.drop (last + 1) = payload at rest
      rw [← rest, List.length_drop]
      have taken : window.length ≤ input.length := by
        change (input.take preambleMaxLength).length ≤ input.length
        rw [List.length_take]
        exact Nat.min_le_right _ _
      have used : input.length - (input.length - (last + 1)) = last + 1 := by omega
      rw [used]
  · rw [ite_eq_right found] at header
    split at header <;> contradiction

/-- A native call decodes the element suffix of a compressed chunk after
reading its preamble. EthLib's full-block decoder checks the same output
length before checksum verification. -/
theorem decodeCompressedBody {body payload : List UInt8} {declared : Nat}
    (enough : 4 ≤ body.length) (header : readPreamble (body.drop 4) = .ok (declared, payload))
    (limit : declared ≤ maxChunkLength) :
    (decodeChunk compressedType body).mapError frameRefusal =
      (uncompressBlock payload declared).bind (fun output =>
        (verifyChecksum (body.take 4) output.data.toList).mapError frameRefusal) := by
  have notShort : ¬body.length < 4 := by omega
  have notLarge : ¬maxChunkLength < declared := by omega
  simp only [decodeChunk, beq_self_eq_true, ite_true, notShort, ite_false, header, notLarge,
    decompressList, decompressToArray]
  unfold uncompressBlock
  cases elements : decompressElements declared payload ByteArray.empty payload.length with
  | error cause =>
    rfl
  | ok decoded =>
    by_cases fits : decoded.size = declared <;>
      simp [fits, frameRefusal, bind, Except.bind, Except.map, Except.mapError]

theorem decodeRawBody {body : List UInt8} (enough : 4 ≤ body.length)
    (limit : (body.drop 4).length ≤ maxChunkLength) :
    (decodeChunk uncompressedType body).mapError frameRefusal =
      (verifyChecksum (body.take 4) (body.drop 4)).mapError frameRefusal := by
  have notShort : ¬body.length < 4 := by omega
  have notLarge : ¬maxChunkLength < body.length - 4 := by
    rw [List.length_drop] at limit
    omega
  have distinct : (uncompressedType == compressedType) = false := by decide
  simp [decodeChunk, distinct, notShort, notLarge]

theorem decodeIdentifierBody (body : List UInt8) :
    (decodeChunk streamIdentifierType body).mapError frameRefusal =
      if body = streamIdentifier.drop 4 then .ok [] else .error .streamIdentifier := by
  have compressed : (streamIdentifierType == compressedType) = false := by decide
  have raw : (streamIdentifierType == uncompressedType) = false := by decide
  by_cases same : body = streamIdentifier.drop 4
  · simp [decodeChunk, compressed, raw, same, Except.mapError]
  · simp [decodeChunk, compressed, raw, same, Except.mapError, frameRefusal]

theorem decodeSkippableBody {tag : UInt8} {body : List UInt8} (high : 128 ≤ tag.toNat)
    (notIdentifier : tag ≠ streamIdentifierType) :
    (decodeChunk tag body).mapError frameRefusal = .ok [] := by
  have notCompressed : tag ≠ compressedType := by
    intro equal
    rw [equal] at high
    exact (by decide : ¬128 ≤ compressedType.toNat) high
  have notRaw : tag ≠ uncompressedType := by
    intro equal
    rw [equal] at high
    exact (by decide : ¬128 ≤ uncompressedType.toNat) high
  have notReserved : ¬tag < (0x80 : UInt8) := by
    change ¬tag.toNat < 128
    omega
  simp [decodeChunk, notCompressed, notRaw, notIdentifier, notReserved, Except.mapError]

end Snappy.FrameUncompress
