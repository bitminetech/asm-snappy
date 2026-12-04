import SnappyProofs.FrameUncompress.RISCV64CompressedPayload
import SnappyProofs.FrameUncompress.RISCV64ChecksumValue
import SnappyReference.Frame

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar
open SnappyReference EthLib.Networking.Snappy
open Snappy.Crc32c.RISCV64 (maskedOutput)

@[local simp] private theorem throwRefusal {α : Type} (why : Refusal) :
    (throwThe Refusal why : Except Refusal α) = .error why := rfl

@[local simp] private theorem throwRefusalPlain {α : Type} (why : Refusal) :
    (throw why : Except Refusal α) = .error why := rfl

def inputPart (p : Placement) (offset width : Nat) : List UInt8 := (p.bytes.data.toList.drop offset).take width

theorem inputPartLength {p : Placement} {offset width : Nat} (available : offset + width ≤ p.bytes.size) :
    (inputPart p offset width).length = width := by
  unfold inputPart
  rw [List.length_take, List.length_drop, Array.length_toList, Nat.min_eq_left]
  change width ≤ p.bytes.size - offset
  omega

theorem inputPartDrop (p : Placement) (offset width taken : Nat) :
    (inputPart p offset width).drop taken = inputPart p (offset + taken) (width - taken) := by
  rw [inputPart, inputPart, List.drop_take, List.drop_drop]

theorem bodyBytesList (p : Placement) (offset width : Nat) :
    (bodyBytes p offset width).data.toList = inputPart p offset width := by
  unfold bodyBytes inputPart
  rw [ByteArray.data_extract, Array.toList_extract, List.extract, Nat.add_sub_cancel_left]

theorem compressedElementsList (p : Placement) (used packed taken : Nat) :
    packedElements p used packed taken = (compressedBytes p used (packed + 4)).drop taken := by
  unfold packedElements compressedBytes blockPlacement readerPlacement
  change inputPart p (used + 8 + taken) (packed - taken) =
    (inputPart p (used + 8) (packed + 4 - 4)).drop taken
  rw [Nat.add_sub_cancel_right, inputPartDrop]

private theorem checkBytes {p : Placement} {offset : Nat} (fits : offset + 4 ≤ p.bytes.size) :
    inputPart p offset 4 =
      [p.bytes[offset]!, p.bytes[offset + 1]!, p.bytes[offset + 2]!, p.bytes[offset + 3]!] := by
  apply List.ext_get
  · rw [inputPartLength fits]
    rfl
  · intro i hi hj
    change (inputPart p offset 4)[i] = [p.bytes[offset]!, p.bytes[offset + 1]!, p.bytes[offset + 2]!, p.bytes[offset + 3]!][i]
    have items := inputPartLength fits
    have small : i < 4 := by omega
    have h : (inputPart p offset 4)[i] = p.bytes[offset + i]'(by omega) := by
      simp only [inputPart, List.getElem_take, List.getElem_drop, Array.getElem_toList]
      rfl
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rw [h]
    rcases cases with rfl | rfl | rfl | rfl
    · simpa only [Nat.add_zero, List.getElem_cons_zero] using (getElem!_pos p.bytes offset (by omega)).symm
    · exact (getElem!_pos p.bytes (offset + 1) (by omega)).symm
    · exact (getElem!_pos p.bytes (offset + 2) (by omega)).symm
    · exact (getElem!_pos p.bytes (offset + 3) (by omega)).symm

theorem checksumReference {p : Placement} {offset width : Nat} (hasChecksum : 4 ≤ width)
    (fits : offset + width ≤ p.bytes.size) (data : ByteArray) :
    (verifyChecksum ((inputPart p offset width).take 4) data.data.toList).mapError frameRefusal =
    if maskedOutput data = suppliedChecksum p offset then .ok data.data.toList else .error .checksum := by
  have bound : offset + 4 ≤ p.bytes.size := by omega
  have parts : (inputPart p offset width).take 4 = inputPart p offset 4 := by
    simp only [inputPart, List.take_take, Nat.min_eq_left hasChecksum]
  rw [parts, checkBytes bound]
  let a := p.bytes[offset]!
  let b := p.bytes[offset + 1]!
  let c := p.bytes[offset + 2]!
  let d := p.bytes[offset + 3]!
  let numeric := EthLib.Base.ByteOrder.ofLE #v[a,b,c,d]
  let supplied := UInt32.ofNat numeric
  let computed := maskedCrc data
  have rendered : (⟨data.data.toList.toArray⟩ : ByteArray) = data := by cases data; simp
  have size : numeric < 2^32 := by
    have ha : a.toNat < 256 := a.toBitVec.isLt
    have hb : b.toNat < 256 := b.toBitVec.isLt
    have hc : c.toNat < 256 := c.toBitVec.isLt
    have hd : d.toNat < 256 := d.toBitVec.isLt
    unfold numeric
    rw [EthLib.Base.ByteOrder.ofLE_eq_foldr]
    change a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat)) < 2^32
    omega
  have stored : (supplied.toBitVec.setWidth 64) = suppliedChecksum p offset := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
    change supplied.toNat = (checksumWord a b c d).toNat
    rw [checksumWordValue]
    change numeric % (2^32) = numeric
    exact Nat.mod_eq_of_lt size
  have compare : maskedOutput data = suppliedChecksum p offset ↔ supplied = computed := by
    rw [← stored]
    constructor
    · intro h
      apply UInt32.toNat_inj.mp
      have a := congrArg BitVec.toNat h
      change (computed.toBitVec.setWidth 64).toNat = (supplied.toBitVec.setWidth 64).toNat at a
      rw [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)] at a
      exact a.symm
    · intro h
      change computed.toBitVec.setWidth 64 = supplied.toBitVec.setWidth 64
      rw [h]
  change (if supplied == maskedCrc ⟨data.data.toList.toArray⟩ then Except.ok data.data.toList
    else Except.error (.checksumMismatch supplied (maskedCrc ⟨data.data.toList.toArray⟩))).mapError frameRefusal = _
  rw [rendered]
  by_cases h : supplied = computed
  · have good := compare.mpr h
    change Except.mapError frameRefusal ((if supplied == computed then _ else _) : Except FrameError (List UInt8)) = _
    simp [h, good, Except.mapError]
  · have wrong : ¬maskedOutput data = suppliedChecksum p offset := fun good => h (compare.mp good)
    change Except.mapError frameRefusal ((if supplied == computed then _ else _) : Except FrameError (List UInt8)) = _
    simp [h, wrong, Except.mapError, frameRefusal]

def rawDataAnswer (p : Placement) (used size need : Nat) : Except Refusal ByteArray :=
  if size < 4 then .error .chunkLength else
  match rawFailure need (size - 4) with
  | some why => .error why
  | none =>
    let bytes := bodyBytes p (used + 8) (size - 4)
    checksumAnswer p used bytes

def packedDataAnswer (p : Placement) (used size need : Nat) : Except Refusal ByteArray :=
  if size < 4 then .error .chunkLength else
  match compressedLength p used size with
  | none => .error .corrupt
  | some (n, taken) =>
    if 65536 < n then .error .chunkLength else if need < n then .error .tooLong else
    match packedResult p used (size - 4) n taken with
    | none => .error .corrupt
    | some bytes =>
      checksumAnswer p used bytes

def dataReference (need : Nat) (tag : UInt8) (body : List UInt8) : Except Refusal (List UInt8) := do
  let n ← readDataLength tag body
  if maxChunkLength < n then throw .chunkLength
  if need < n then throw .tooLong
  (decodeChunk tag body).mapError frameRefusal

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 100000 in
theorem rawAnswerReference {p : Placement} {used size need : Nat} (available : used + 4 + size ≤ p.bytes.size) :
    dataReference need uncompressedType (inputPart p (used + 4) size) =
      (rawDataAnswer p used size need).map (·.data.toList) := by
  let body := inputPart p (used + 4) size
  have bodySize := inputPartLength (p := p) (offset := used + 4) (width := size) available
  by_cases short : size < 4
  · simp [dataReference, rawDataAnswer, readDataLength, compressedType, uncompressedType, bodySize, short, bind, Except.bind, Except.map]
  · have length : readDataLength uncompressedType body = .ok (size - 4) := by
      simp [body, readDataLength, compressedType, uncompressedType, bodySize, short]
    have remain : body.drop 4 = (bodyBytes p (used + 8) (size - 4)).data.toList := by
      change (inputPart p (used + 4) size).drop 4 = _
      rw [bodyBytesList, inputPartDrop]
    have sizeRead : (body.drop 4).length = size - 4 := by
      rw [List.length_drop, show body.length = size from bodySize]
    change dataReference need uncompressedType body = _
    unfold dataReference rawDataAnswer rawFailure
    rw [length, ite_eq_right short]
    by_cases large : 65536 < size - 4
    · simp [maxChunkLength, large, bind, Except.bind, Except.map]
    · by_cases long : need < size - 4
      · simp [maxChunkLength, large, long, bind, Except.bind, Except.map]
      · have decoded : decodeChunk uncompressedType body =
          verifyChecksum (body.take 4) (bodyBytes p (used + 8) (size - 4)).data.toList := by
          rw [← remain]
          simp [decodeChunk, uncompressedType, compressedType, body, bodySize, short, sizeRead, maxChunkLength, large]
        have crc := checksumReference (p := p) (offset := used + 4) (by omega : 4 ≤ size) available
          (bodyBytes p (used + 8) (size - 4))
        change (verifyChecksum (body.take 4) (bodyBytes p (used + 8) (size - 4)).data.toList).mapError frameRefusal = _ at crc
        by_cases valid : maskedOutput (bodyBytes p (used + 8) (size - 4)) = suppliedChecksum p (used + 4) <;>
          simp [maxChunkLength, large, long, bind, Except.bind, decoded, crc, valid, Except.map, checksumAnswer]

private theorem uncompressError {input : List UInt8} {declared : Nat} {why : Refusal}
    (result : uncompressBlock input declared = .error why) : why = .corrupt := by
  unfold uncompressBlock at result
  cases decoded : decompressElements declared input ByteArray.empty input.length with
  | error cause => simpa [decoded, Except.mapError, bind, Except.bind] using result.symm
  | ok bytes =>
    by_cases same : bytes.size = declared
    · simp [decoded, Except.mapError, bind, Except.bind, same] at result
    · simpa [decoded, Except.mapError, bind, Except.bind, same] using result.symm

private theorem missingPreamble {input : List UInt8} (read : SnappyReference.readLength input = none) :
    ∃ error, readPreamble input = .error error := by
  unfold SnappyReference.readLength at read
  cases parsed : readPreamble input with
  | error reason => exact ⟨reason, rfl⟩
  | ok result => simp [parsed, Except.toOption] at read

set_option maxRecDepth 15000 in
private theorem packedChecksum {p : Placement} {used width n taken : Nat}
    (enough : 4 ≤ width) (available : used + 4 + width ≤ p.bytes.size) :
    (uncompressBlock (packedElements p used (width - 4) taken) n).bind (fun data =>
      (verifyChecksum ((inputPart p (used + 4) width).take 4) data.data.toList).mapError frameRefusal) =
    (match packedResult p used (width - 4) n taken with
      | none => Except.error Refusal.corrupt
      | some data => checksumAnswer p used data).map
        (fun data : ByteArray => data.data.toList) := by
  unfold packedResult
  cases run : uncompressBlock (packedElements p used (width - 4) taken) n with
  | error error =>
    have corrupt := uncompressError run
    subst error
    rfl
  | ok bytes =>
    change (verifyChecksum ((inputPart p (used + 4) width).take 4) bytes.data.toList).mapError frameRefusal = _
    rw [checksumReference enough available]
    unfold checksumAnswer
    change (if maskedOutput bytes = suppliedChecksum p (used + 4) then Except.ok bytes.data.toList else Except.error Refusal.checksum) =
      (if maskedOutput bytes = suppliedChecksum p (used + 4) then Except.ok bytes else Except.error Refusal.checksum).map (fun x : ByteArray => x.data.toList)
    split <;> rfl

theorem dataReferenceAtLength {need n : Nat} {tag : UInt8} {body : List UInt8}
    (length : readDataLength tag body = .ok n) :
    dataReference need tag body =
      if 65536 < n then .error .chunkLength else if need < n then .error .tooLong else
      (decodeChunk tag body).mapError frameRefusal := by
  unfold dataReference
  rw [length]
  by_cases large : 65536 < n
  · simp [maxChunkLength, large, bind, Except.bind]
  · by_cases long : need < n <;> simp [maxChunkLength, large, long, bind, Except.bind]

set_option maxRecDepth 26000 in
theorem packedAnswerReference {p : Placement} {used size need : Nat}
    (available : used + 4 + size ≤ p.bytes.size) :
    dataReference need compressedType (inputPart p (used + 4) size) =
      (packedDataAnswer p used size need).map (·.data.toList) := by
  let body := inputPart p (used + 4) size
  have length : body.length = size := inputPartLength available
  change dataReference need compressedType body = _
  by_cases short : size < 4
  · simp [dataReference, packedDataAnswer, readDataLength, length, short, bind, Except.bind, Except.map]
  · have source : body.drop 4 = compressedBytes p used size := by
      change (inputPart p (used + 4) size).drop 4 = inputPart p (used + 8) (size - 4)
      rw [inputPartDrop]
    have enough : 4 ≤ size := by omega
    unfold packedDataAnswer
    rw [ite_eq_right short]
    cases lengthRead : compressedLength p used size with
    | none =>
      obtain ⟨err, parsed⟩ := missingPreamble lengthRead
      have unreadable : readDataLength compressedType body = .error .corrupt := by
        simp [readDataLength, length, short, source, parsed, Except.map, Except.mapError]
      unfold dataReference
      rw [unreadable]
      rfl
    | some result =>
      obtain ⟨n,taken⟩ := result
      have read := (lengthReference lengthRead).1
      have readLength' : readDataLength compressedType body = .ok n := by
        simp [readDataLength, length, short, source, read, Except.mapError, Except.map]
      rw [dataReferenceAtLength readLength']
      change _ = (if 65536 < n then Except.error Refusal.chunkLength else
        if need < n then Except.error Refusal.tooLong else
        match packedResult p used (size - 4) n taken with
        | none => Except.error Refusal.corrupt
        | some data => checksumAnswer p used data).map (fun x : ByteArray => x.data.toList)
      by_cases large : 65536 < n
      · rw [ite_eq_left large, ite_eq_left large]
        rfl
      · rw [ite_eq_right large, ite_eq_right large]
        by_cases long : need < n
        · rw [ite_eq_left long, ite_eq_left long]
          rfl
        · rw [ite_eq_right long, ite_eq_right long]
          have remain : packedElements p used (size - 4) taken = (compressedBytes p used size).drop taken := by
            have h := compressedElementsList p used (size - 4) taken
            rwa [Nat.sub_add_cancel enough] at h
          have preamble := source.symm ▸ read
          have related := Snappy.FrameUncompress.decodeCompressedBody (body := body)
            (length.symm ▸ enough) preamble (Nat.le_of_not_gt large)
          rw [source, ← remain] at related
          exact related.trans (packedChecksum enough available)

end Snappy.FrameUncompress.RISCV64
