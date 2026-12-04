import SnappyProofs.FrameUncompress.X86_64Compressed

namespace Snappy.FrameUncompress.X86_64

open SnappyReference EthLib.Networking.Snappy

theorem acceptsCompressedPayload {need : Nat} {encoded : List UInt8} {bytes : ByteArray}
    (decoded : compressedPayload need encoded = .ok bytes) :
    ∃ n taken, readLength encoded = some (n, taken) ∧ ¬(65536 < n ∨ need < n) ∧
      uncompressBlock (encoded.drop taken) n = .ok bytes := by
  cases read : readLength encoded with
  | none =>
    obtain ⟨cause, error⟩ := compressedMissing read
    simp [compressedPayload, error, bind, Except.bind, Except.mapError] at decoded
  | some info =>
    obtain ⟨n, taken⟩ := info
    have parsed := compressedPreamble read
    by_cases tooLarge : 65536 < n
    · simp [compressedPayload, parsed, compressedLimit, tooLarge, bind, Except.bind, Except.mapError] at decoded
    by_cases tooLong : need < n
    · simp [compressedPayload, parsed, compressedLimit, tooLarge, tooLong, bind, Except.bind, Except.mapError] at decoded
    exact ⟨n, taken, rfl, not_or.mpr ⟨tooLarge, tooLong⟩, by
      simpa [compressedPayload, parsed, compressedLimit, tooLarge, tooLong, bind, Except.bind,
        Except.mapError] using decoded⟩

theorem compressedPayloadLength {need : Nat} {encoded : List UInt8} {bytes : ByteArray}
    (decoded : compressedPayload need encoded = .ok bytes) :
    bytes.size ≤ need ∧ ∃ elements, readPreamble encoded = .ok (bytes.size, elements) := by
  obtain ⟨declared, taken, parsed, limits, good⟩ := acceptsCompressedPayload decoded
  have size := compressedDecodeLength good
  have enough : declared ≤ need := by have short := (not_or.mp limits).2; omega
  exact ⟨size.symm ▸ enough, encoded.drop taken, size.symm ▸ compressedPreamble parsed⟩

/-- Complete a compressed chunk by checking its four-byte checksum after the
callable preamble and element-decoding path. -/
theorem compressedPayloadChecksum (need : Nat) {body : List UInt8} (enough : 4 ≤ body.length) :
    (do
      let length ← readDataLength compressedType body
      compressedLimit length need
      (decodeChunk compressedType body).mapError frameRefusal : Except Refusal (List UInt8)) =
    (compressedPayload need (body.drop 4)).bind (fun decoded =>
      (verifyChecksum (body.take 4) decoded.data.toList).mapError frameRefusal) := by
  have notShort : ¬body.length < 4 := by omega
  have lengthRef : readDataLength compressedType body =
      ((readPreamble (body.drop 4)).map (·.1)).mapError (fun _ => Refusal.corrupt) := by
    simp only [readDataLength, beq_self_eq_true, Bool.true_or, ite_true, ite_eq_right notShort]
  rw [lengthRef, compressedPayload]
  cases header : readPreamble (body.drop 4) with
  | error reason => simp [Except.mapError, Except.map, bind, Except.bind]
  | ok values =>
    obtain ⟨declared, elements⟩ := values
    by_cases large : 65536 < declared
    · simp [compressedLimit, large, Except.mapError, Except.map, bind, Except.bind]
    by_cases long : need < declared
    · simp [compressedLimit, large, long, Except.mapError, Except.map, bind, Except.bind]
    · have limit : declared ≤ maxChunkLength := by
        change declared ≤ 65536
        omega
      have decode := decodeCompressedBody enough header limit
      simpa [header, compressedLimit, large, long, Except.mapError, Except.map, bind, Except.bind,
        pure, Except.pure] using decode

end Snappy.FrameUncompress.X86_64
