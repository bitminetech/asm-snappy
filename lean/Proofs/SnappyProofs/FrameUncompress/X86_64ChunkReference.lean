import SnappyProofs.FrameUncompress.X86_64DataReference
import SnappyProofs.FrameUncompress.X86_64NonData
import SnappyProofs.FrameUncompress.X86_64Envelope

namespace Snappy.FrameUncompress.X86_64

open EthLib.Networking.Snappy
open EthLib.Base.ByteOrder (ofLE)

def envelopeRefusal (p : Placement) (used width : Nat) (tag : UInt8) : Option Refusal :=
  if missingIdentifier used tag then some .identifier
  else if reservedTag tag then some .unskippable
  else if p.bytes.size < used + 4 + width then some .shortInput
  else none

def ethlibPacket (need : Nat) (tag : UInt8) (width : Nat) (rest : List UInt8) :
    Except SnappyReference.Refusal Chunk :=
  let body := rest.take width
  (SnappyReference.readDataLength tag body).bind fun length =>
    if maxChunkLength < length then .error .chunkLength
    else if need < length then .error .tooLong
    else ((decodeChunk tag body).mapError SnappyReference.frameRefusal).map
      (fun decoded => ⟨length, decoded, 4 + width, rest.drop width⟩)

@[local simp] private theorem throwRefusal {α : Type} (why : SnappyReference.Refusal) :
    (throw why : Except SnappyReference.Refusal α) = .error why := rfl

theorem bodyAfterHeader {p : Placement} {used : Nat} {tag low middle high : UInt8} {rest : List UInt8}
    (shape : remaining p.bytes used = tag :: low :: middle :: high :: rest) :
    remaining p.bytes (used + 4) = rest := by
  have drops : (remaining p.bytes used).drop 4 = rest := by rw [shape]; rfl
  rw [remaining, List.drop_drop] at drops
  exact drops

theorem bodyTail {p : Placement} {used width : Nat} {tag low middle high : UInt8} {rest : List UInt8}
    (shape : remaining p.bytes used = tag :: low :: middle :: high :: rest) :
    rest.drop width = remaining p.bytes (used + (4 + width)) := by
  rw [← bodyAfterHeader shape, remaining, remaining, List.drop_drop, Nat.add_assoc]

theorem packetByHeader {p : Placement} {used : Nat} {tag low middle high : UInt8} {rest : List UInt8}
    (need : Nat) (shape : remaining p.bytes used = tag :: low :: middle :: high :: rest) :
    nextChunk need (decide (used = 0)) (remaining p.bytes used) =
      let width := ofLE #v[low, middle, high]
      match envelopeRefusal p used width tag with
      | none => ethlibPacket need tag width rest
      | some reason => .error reason.reason := by
  let width := ofLE #v[low, middle, high]
  change _ = match envelopeRefusal p used width tag with
    | none => ethlibPacket need tag width rest
    | some reason => .error reason.reason
  have tailLength : rest.length = p.bytes.size - (used + 4) := by
    rw [← bodyAfterHeader shape, remainingSize]
  have short : rest.length < width ↔ p.bytes.size < used + 4 + width := by
    have nonneg : used + 4 ≤ p.bytes.size := by
      have size := remainingSize p.bytes used
      rw [shape] at size
      simp only [List.length_cons] at size
      omega
    rw [tailLength]
    omega
  have tagEq : tag.toNat = 255 ↔ tag = streamIdentifierType := by
    change tag.toNat = streamIdentifierType.toNat ↔ _
    exact UInt8.toNat_inj
  have missing : (used = 0 ∧ tag ≠ streamIdentifierType) ↔ missingIdentifier used tag := by
    exact ⟨fun ⟨first, different⟩ => ⟨first, fun eq => different (tagEq.mp eq)⟩,
      fun ⟨first, different⟩ => ⟨first, fun eq => different (tagEq.mpr eq)⟩⟩
  have reserved : ((2 : UInt8) ≤ tag ∧ tag < (128 : UInt8)) ↔ reservedTag tag := by
    rfl
  rw [shape]
  by_cases id : missingIdentifier used tag
  · simp [nextChunk, envelopeRefusal, missing, id, Refusal.reason, bind, Except.bind]
  by_cases taken : reservedTag tag
  · simp [nextChunk, envelopeRefusal, missing, reserved, id, taken, Refusal.reason, bind, Except.bind]
  by_cases past : p.bytes.size < used + 4 + width
  · simp [nextChunk, envelopeRefusal, missing, reserved, id, taken, short.mpr past, past, Refusal.reason, width, bind, Except.bind]
  · have enough : ¬rest.length < width := fun tooShort => past (short.mp tooShort)
    simp [nextChunk, envelopeRefusal, missing, reserved, id, taken, enough, past,
      bind, Except.bind, ethlibPacket, Except.map, pure, Except.pure, width]

theorem ethlibPacketMap {need width : Nat} {tag : UInt8} {rest : List UInt8}
    (exactSize : ∀ bytes, readDataChunk need tag (rest.take width) = .ok bytes →
      SnappyReference.readDataLength tag (rest.take width) = .ok bytes.length) :
    ethlibPacket need tag width rest =
      (readDataChunk need tag (rest.take width)).map (fun bytes => ⟨bytes.length, bytes, 4 + width, rest.drop width⟩) := by
  cases length : SnappyReference.readDataLength tag (rest.take width) with
  | error e => simp [ethlibPacket, readDataChunk, length, bind, Except.bind, Except.map]
  | ok n =>
    by_cases large : 65536 < n
    · simp [ethlibPacket, readDataChunk, length, large, maxChunkLength, compressedLimit, bind, Except.bind, Except.map]
    by_cases long : need < n
    · simp [ethlibPacket, readDataChunk, length, large, long, maxChunkLength, compressedLimit, bind, Except.bind, Except.map]
    cases decoded : (decodeChunk tag (rest.take width)).mapError SnappyReference.frameRefusal with
    | error e => simp [ethlibPacket, readDataChunk, length, large, long, maxChunkLength, compressedLimit,
        bind, Except.bind, Except.map, decoded]
    | ok bytes =>
      have exactResult : readDataChunk need tag (rest.take width) = .ok bytes := by
        simpa [readDataChunk, length, large, long, compressedLimit, bind, Except.bind] using decoded
      have sizes := Except.ok.inj (length.symm.trans (exactSize bytes exactResult))
      subst n
      simp [ethlibPacket, readDataChunk, length, large, long, maxChunkLength, compressedLimit,
        bind, Except.bind, Except.map, decoded]

theorem dataResultDecoded {p : Placement} {packed : Bool} {offset width need : Nat} {bytes : ByteArray}
    (accepted : dataResult p packed offset width need = .ok bytes) :
    dataPayload p packed (offset + 4) (width - 4) need = .ok bytes := by
  unfold dataResult at accepted
  cases earlier : dataPayload p packed (offset + 4) (width - 4) need with
  | error e => simp [earlier, Except.bind] at accepted
  | ok decoded =>
    rw [earlier] at accepted
    change (if payloadChecksum p offset = (maskedCrc decoded).toBitVec then Except.ok decoded else Except.error SnappyReference.Refusal.checksum) = _ at accepted
    split at accepted
    · exact congrArg Except.ok (Except.ok.inj accepted)
    · cases accepted

theorem packingLength {p : Placement} {offset width need : Nat} {bytes : ByteArray}
    (short : 4 ≤ width) (bodyFits : offset + width ≤ p.bytes.size)
    (decoded : dataResult p true offset width need = .ok bytes) :
    SnappyReference.readDataLength compressedType (inputPart p offset width) = .ok bytes.size := by
  have selected := dataResultDecoded decoded
  change compressedPayload need (inputPart p (offset + 4) (width - 4)) = .ok bytes at selected
  obtain ⟨_, elements, read⟩ := compressedPayloadLength selected
  have nonempty : ¬(inputPart p offset width).length < 4 := by rw [inputPartLength bodyFits]; omega
  simp [SnappyReference.readDataLength, nonempty, dataTail, read, Except.map, Except.mapError]

theorem rawLength {p : Placement} {offset width need : Nat} {bytes : ByteArray}
    (short : 4 ≤ width) (fits : offset + width ≤ p.bytes.size)
    (decoded : dataResult p false offset width need = .ok bytes) :
    SnappyReference.readDataLength uncompressedType (inputPart p offset width) = .ok bytes.size := by
  have selected := dataResultDecoded decoded
  change (match rawLimitError (width - 4) need with
    | none => Except.ok (rawBytes p (offset + 4) (width - 4))
    | some reason => Except.error reason.reason) = Except.ok bytes at selected
  have proper : bytes = rawBytes p (offset + 4) (width - 4) := by
    split at selected
    · exact (Except.ok.inj selected).symm
    · contradiction
  have slice : offset + 4 + (width - 4) ≤ p.bytes.size := by omega
  have nonempty : ¬width < 4 := by omega
  rw [proper, rawBytesLength slice]
  simp [SnappyReference.readDataLength, inputPartLength fits, nonempty, compressedType, uncompressedType]

theorem dataPacketResult {p : Placement} {used width need : Nat} {tag : UInt8} {rest : List UInt8}
    (source : remaining p.bytes (used + 4) = rest) (tagData : tag.toNat ≤ 1)
    (short : 4 ≤ width) (fits : used + 4 + width ≤ p.bytes.size) :
    ethlibPacket need tag width rest =
      (dataResult p (decide (tag.toNat = 0)) (used + 4) width need).map
        (fun bytes => ⟨bytes.size, bytes.data.toList, 4 + width, rest.drop width⟩) := by
  have view : rest.take width = inputPart p (used + 4) width := by rw [← source]; rfl
  by_cases packed : tag.toNat = 0
  · have actual : tag = compressedType := UInt8.toNat_inj.mp packed
    subst tag
    have ref := dataReferencePacked (p := p) (offset := used + 4) (need := need) short fits
    have exactSize (output : List UInt8) (decoded : readDataChunk need compressedType (rest.take width) = .ok output) :
        SnappyReference.readDataLength compressedType (rest.take width) = .ok output.length := by
      rw [view, ref] at decoded
      cases answer : dataResult p true (used + 4) width need with
      | error e => simp [answer, Except.map] at decoded
      | ok bytes =>
        have value : bytes.data.toList = output := by simpa [answer, Except.map] using decoded
        rw [← value, Array.length_toList, ByteArray.size_data, view]
        exact packingLength short fits answer
    rw [ethlibPacketMap exactSize, view, ref]
    cases result : dataResult p true (used + 4) width need <;> simp [compressedType, Except.map, Array.length_toList, result]
  · have actual : tag = uncompressedType := UInt8.toNat_inj.mp (by change tag.toNat = 1; omega)
    subst tag
    have ref := dataReferenceRaw (p := p) (offset := used + 4) (need := need) short fits
    have exactSize (output : List UInt8) (decoded : readDataChunk need uncompressedType (rest.take width) = .ok output) :
        SnappyReference.readDataLength uncompressedType (rest.take width) = .ok output.length := by
      rw [view, ref] at decoded
      cases answer : dataResult p false (used + 4) width need with
      | error e => simp [answer, Except.map] at decoded
      | ok bytes =>
        have value : bytes.data.toList = output := by simpa [answer, Except.map] using decoded
        rw [← value, Array.length_toList, ByteArray.size_data, view]
        exact rawLength short fits answer
    rw [ethlibPacketMap exactSize, view, ref]
    cases result : dataResult p false (used + 4) width need <;> simp [uncompressedType, Except.map, Array.length_toList, result]

theorem shortDataPacket {p : Placement} {used width need : Nat} {tag : UInt8} {rest : List UInt8}
    (source : remaining p.bytes (used + 4) = rest) (tagData : tag.toNat ≤ 1)
    (short : width < 4) (fits : used + 4 + width ≤ p.bytes.size) :
    ethlibPacket need tag width rest = .error .chunkLength := by
  have view : rest.take width = inputPart p (used + 4) width := by rw [← source]; rfl
  have count := inputPartLength fits
  have kind : tag = compressedType ∨ tag = uncompressedType := by
    by_cases zero : tag.toNat = 0
    · exact .inl (UInt8.toNat_inj.mp zero)
    · exact .inr (UInt8.toNat_inj.mp (by change tag.toNat = 1; omega))
  rcases kind with rfl | rfl <;>
    simp [ethlibPacket, view, SnappyReference.readDataLength, count, short, compressedType, uncompressedType,
      Except.bind]

theorem nonDataPacket {p : Placement} {used width need : Nat} {tag : UInt8} {rest : List UInt8}
    (source : remaining p.bytes (used + 4) = rest) (tagOther : 1 < tag.toNat) (allowed : ¬reservedTag tag) :
    ethlibPacket need tag width rest =
      ((nonDataResult p tag used width).mapError Refusal.reason).map
        (fun _ => ⟨0, [], 4 + width, rest.drop width⟩) := by
  have view : rest.take width = inputPart p (used + 4) width := by rw [← source]; rfl
  have nonPacked : tag ≠ compressedType := by
    intro eq
    rw [eq] at tagOther
    exact (by decide : ¬1 < compressedType.toNat) tagOther
  have nonRaw : tag ≠ uncompressedType := by
    intro eq
    rw [eq] at tagOther
    exact (by decide : ¬1 < uncompressedType.toNat) tagOther
  have nonSmall : ¬tag < (128 : UInt8) := by
    intro h
    apply allowed
    change 2 ≤ tag.toNat ∧ tag.toNat < 128
    exact ⟨tagOther, h⟩
  have tagEq : tag.toNat = 255 ↔ tag = streamIdentifierType := by
    change tag.toNat = streamIdentifierType.toNat ↔ _
    exact UInt8.toNat_inj
  have zeroLength : SnappyReference.readDataLength tag (inputPart p (used + 4) width) = .ok 0 := by
    simp [SnappyReference.readDataLength, nonPacked, nonRaw]
  unfold ethlibPacket
  dsimp only
  rw [view, zeroLength]
  by_cases stream : tag = streamIdentifierType
  · subst tag
    have identifier := decodeIdentifierBody (inputPart p (used + 4) width)
    have isStream : streamIdentifierType.toNat = 255 := rfl
    rw [identifier]
    by_cases magic : inputPart p (used + 4) width = streamIdentifier.drop 4 <;>
      simp [nonDataResult, isStream, magic, Except.bind, Except.mapError, Except.map, Refusal.reason]
  · have notStream : ¬tag.toNat = 255 := fun equal => stream (tagEq.mp equal)
    have high : 128 ≤ tag.toNat := by
      change ¬tag.toNat < 128 at nonSmall
      omega
    rw [decodeSkippableBody (body := inputPart p (used + 4) width) high stream]
    simp [nonDataResult, notStream, Except.bind, Except.mapError, Except.map]

end Snappy.FrameUncompress.X86_64
