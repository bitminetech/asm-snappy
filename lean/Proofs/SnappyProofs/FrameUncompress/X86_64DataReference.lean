import SnappyProofs.FrameUncompress.X86_64DataChunk

namespace Snappy.FrameUncompress.X86_64

open EthLib.Networking.Snappy
open SnappyReference

def readDataChunk (need : Nat) (tag : UInt8) (body : List UInt8) : Except SnappyReference.Refusal (List UInt8) := do
  let len ← readDataLength tag body
  compressedLimit len need
  (decodeChunk tag body).mapError frameRefusal

theorem takeChecksum {p : Placement} {offset width : Nat} (enough : 4 ≤ width) :
    (inputPart p offset width).take 4 = inputPart p offset 4 := by
  simp only [inputPart, List.take_take, Nat.min_eq_left enough]

theorem checksumReference {p : Placement} {offset width : Nat} (enough : 4 ≤ width) (bytes : ByteArray) :
    (verifyChecksum ((inputPart p offset width).take 4) bytes.data.toList).mapError frameRefusal =
      if payloadChecksum p offset = (maskedCrc bytes).toBitVec then .ok bytes.data.toList else .error .checksum := by
  rw [takeChecksum enough]
  let saved := UInt32.ofNat (EthLib.Base.ByteOrder.ofLE (inputPart p offset 4).toArray.toVector)
  let crc := maskedCrc bytes
  have list : (⟨bytes.data.toList.toArray⟩ : ByteArray) = bytes := by cases bytes; simp
  have compare : saved.toBitVec = crc.toBitVec ↔ saved = crc :=
    ⟨fun same => by exact UInt32.toNat_inj.mp (congrArg BitVec.toNat same), congrArg UInt32.toBitVec⟩
  change (if saved == maskedCrc ⟨bytes.data.toList.toArray⟩ then Except.ok bytes.data.toList
    else Except.error (FrameError.checksumMismatch saved (maskedCrc ⟨bytes.data.toList.toArray⟩))).mapError frameRefusal =
    if saved.toBitVec = crc.toBitVec then .ok bytes.data.toList else .error .checksum
  rw [list]
  change (if saved == crc then Except.ok bytes.data.toList
    else Except.error (FrameError.checksumMismatch saved crc)).mapError frameRefusal = _
  by_cases same : saved = crc
  · rw [ite_eq_left (compare.mpr same)]
    simp [same, Except.mapError]
  · rw [ite_eq_right (fun equal => same (compare.mp equal))]
    simp [same, Except.mapError, frameRefusal]

theorem dataReferencePacked {p : Placement} {offset width need : Nat}
    (enough : 4 ≤ width) (fit : offset + width ≤ p.bytes.size) :
    readDataChunk need compressedType (inputPart p offset width) =
      (dataResult p true offset width need).map (·.data.toList) := by
  have bodyLen := inputPartLength fit
  have check4 : 4 ≤ (inputPart p offset width).length := by omega
  have complete : readDataChunk need compressedType (inputPart p offset width) =
      (compressedPayload need ((inputPart p offset width).drop 4)).bind (fun decoded =>
        (verifyChecksum ((inputPart p offset width).take 4) decoded.data.toList).mapError frameRefusal) := by
    exact compressedPayloadChecksum need check4
  rw [complete, dataTail]
  unfold dataResult dataPayload
  simp only [ite_true]
  cases decoded : compressedPayload need (inputPart p (offset + 4) (width - 4)) with
  | error e => rfl
  | ok bytes =>
    rw [show (Except.ok bytes).bind (fun decoded =>
      (verifyChecksum ((inputPart p offset width).take 4) decoded.data.toList).mapError frameRefusal) =
        (verifyChecksum ((inputPart p offset width).take 4) bytes.data.toList).mapError frameRefusal from rfl]
    rw [checksumReference enough]
    by_cases good : payloadChecksum p offset = (maskedCrc bytes).toBitVec <;>
      simp [Except.bind, Except.map, good]

theorem dataReferenceRaw {p : Placement} {offset width need : Nat}
    (enough : 4 ≤ width) (fit : offset + width ≤ p.bytes.size) :
    readDataChunk need uncompressedType (inputPart p offset width) =
      (dataResult p false offset width need).map (·.data.toList) := by
  have bodyLen := inputPartLength fit
  have notShort : ¬(inputPart p offset width).length < 4 := by omega
  let bytes := rawBytes p (offset + 4) (width - 4)
  have view : bytes.data.toList = (inputPart p offset width).drop 4 := by
    simp only [bytes, dataTail]
  have size : ((inputPart p offset width).drop 4).length = width - 4 := by rw [List.length_drop, bodyLen]
  have lengthResult : readDataLength uncompressedType (inputPart p offset width) = .ok (width - 4) := by
    simp [readDataLength, compressedType, uncompressedType, bodyLen, show ¬width < 4 by omega]
  unfold readDataChunk dataResult dataPayload rawLimitError
  simp only [lengthResult, bind, Except.bind, Bool.false_eq_true, ite_false]
  unfold compressedLimit
  by_cases large : 65536 < width - 4
  · simp only [large, ite_true]; rfl
  · by_cases short : need < width - 4
    · simp only [large, short, ite_true, ite_false]; rfl
    · have decoded : decodeChunk uncompressedType (inputPart p offset width) =
        verifyChecksum ((inputPart p offset width).take 4) bytes.data.toList := by
        rw [view]
        simp [decodeChunk, uncompressedType, compressedType, notShort, size, maxChunkLength, large]
      have test := checksumReference (p := p) (offset := offset) enough bytes
      by_cases correct : payloadChecksum p offset = (maskedCrc bytes).toBitVec <;>
        simp [large, short, Except.map, decoded, test, bytes, correct]

end Snappy.FrameUncompress.X86_64
