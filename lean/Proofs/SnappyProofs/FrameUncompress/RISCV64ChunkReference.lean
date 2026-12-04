import SnappyProofs.FrameUncompress.RISCV64NonData

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open EthLib.Networking.Snappy SnappyReference
open Snappy.Crc32c.RISCV64 (maskedOutput)

@[local simp] private theorem throwRefusal {α : Type} (why : Refusal) :
    (throwThe Refusal why : Except Refusal α) = .error why := rfl

@[local simp] private theorem throwRefusalPlain {α : Type} (why : Refusal) :
    (throw why : Except Refusal α) = .error why := rfl

private theorem checksumAnswerBytes {p : Placement} {used : Nat} {decoded actual : ByteArray}
    (answer : checksumAnswer p used decoded = .ok actual) : decoded = actual := by
  unfold checksumAnswer at answer
  split at answer
  · exact Except.ok.inj answer
  · cases answer

def bodyAnswer (p : Placement) (used width : Nat) (old : ByteArray) (tag : UInt8) : Except Refusal ByteArray :=
  if tag = streamIdentifierType then identifierAnswer p used width else
  if 1 < tag.toNat then .ok ByteArray.empty else
  if tag = compressedType then packedDataAnswer p used width (phaseQuota p old)
  else rawDataAnswer p used width (phaseQuota p old)

theorem tagData {tag : UInt8} (small : tag.toNat ≤ 1) (notCompressed : tag ≠ compressedType) :
    tag = uncompressedType := by
  have nonzero : tag.toNat ≠ 0 := by
    intro zero
    apply notCompressed
    exact UInt8.toNat_inj.mp zero
  exact UInt8.toNat_inj.mp (by change tag.toNat = 1; omega)

private theorem normalizedInput {p : Placement} {used : Nat} {tag a b c : UInt8} {rest : List UInt8}
    (stream : remaining p.bytes used = tag :: a :: b :: c :: rest) (width : Nat) :
    inputPart p (used + 4) width = rest.take width ∧
    remaining p.bytes (used + 4 + width) = rest.drop width := by
  have tail : remaining p.bytes (used + 4) = rest := by
    have dropped := congrArg (List.drop 4) stream
    simpa [remaining, List.drop_drop] using dropped
  refine ⟨?_, ?_⟩
  · unfold inputPart
    rw [← EthLib.Base.toList_eq_data_toList, ← remaining, tail]
  · rw [← tail, remaining, remaining, List.drop_drop]

private theorem notDataLength (tag : UInt8) (body : List UInt8) (high : 1 < tag.toNat) :
    readDataLength tag body = .ok 0 := by
  have c : tag ≠ compressedType := fun h => by rw [h] at high; exact Nat.not_lt_zero _ high
  have u : tag ≠ uncompressedType := fun h => by rw [h] at high; exact Nat.lt_irrefl _ high
  simp [readDataLength, c, u]

set_option maxRecDepth 10000 in
theorem bodyAnswerReference {p : Placement} {used width : Nat} {old : ByteArray} {tag : UInt8}
    (fit : used + 4 + width ≤ p.bytes.size) (admitted : ¬unsupportedTag tag) :
    dataReference (phaseQuota p old) tag (inputPart p (used + 4) width) =
      (bodyAnswer p used width old tag).map (·.data.toList) := by
  unfold bodyAnswer
  by_cases identifier : tag = streamIdentifierType
  · subst tag
    rw [ite_eq_left rfl]
    have decoded := Snappy.FrameUncompress.decodeIdentifierBody (inputPart p (used + 4) width)
    have length : readDataLength streamIdentifierType (inputPart p (used + 4) width) = .ok 0 :=
      notDataLength _ _ (by decide)
    have correspondence :
        (width = 6 ∧ identifierMatch p (used + 4) 0 6 = true) ↔
        inputPart p (used + 4) width = streamIdentifier.drop 4 := by
      constructor
      · rintro ⟨rfl, valid⟩
        exact (identifierValue fit).mp valid
      · intro equal
        have six : width = 6 := (inputPartLength fit).symm.trans (congrArg List.length equal)
        subst width
        exact ⟨rfl, (identifierValue fit).mpr equal⟩
    unfold identifierAnswer
    rw [dataReferenceAtLength length]
    simp only [show ¬65536 < 0 by omega, ite_false, Nat.not_lt_zero, decoded]
    by_cases equal : inputPart p (used + 4) width = streamIdentifier.drop 4
    · rw [ite_eq_left equal, ite_eq_left (correspondence.mpr equal)]
      rfl
    · rw [ite_eq_right equal, ite_eq_right (fun valid => equal (correspondence.mp valid))]
      rfl
  · rw [ite_eq_right identifier]
    by_cases high : 1 < tag.toNat
    · rw [ite_eq_left high]
      have skip : 128 ≤ tag.toNat := Nat.le_of_not_gt (fun h =>
        admitted (show 2 ≤ tag.toNat ∧ tag.toNat ≤ 127 by omega))
      have decoded := Snappy.FrameUncompress.decodeSkippableBody
        (body := inputPart p (used + 4) width) skip identifier
      rw [dataReferenceAtLength (notDataLength _ _ high)]
      simp only [show ¬65536 < 0 by omega, Nat.not_lt_zero, ite_false, Except.map]
      exact decoded
    · rw [ite_eq_right high]
      by_cases compressed : tag = compressedType
      · subst tag
        rw [ite_eq_left rfl]
        exact packedAnswerReference fit
      · rw [ite_eq_right compressed]
        rw [tagData (by omega) compressed]
        exact rawAnswerReference fit

private theorem uncompressSuccessSize {src : List UInt8} {declared : Nat} {bytes : ByteArray}
    (decoded : uncompressBlock src declared = .ok bytes) : bytes.size = declared := by
  unfold uncompressBlock at decoded
  cases answer : decompressElements declared src ByteArray.empty src.length with
  | error why => simp [answer, Except.mapError, bind, Except.bind] at decoded
  | ok result =>
    by_cases size : result.size = declared
    · have same : result = bytes := by simpa [answer, Except.mapError, bind, Except.bind, size, pure, Except.pure] using decoded
      exact same ▸ size
    · simp [answer, Except.mapError, bind, Except.bind, size] at decoded

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 50000 in
theorem bodyAnswerLength {p : Placement} {used width : Nat} {old bytes : ByteArray} {tag : UInt8}
    (fit : used + 4 + width ≤ p.bytes.size) (ok : bodyAnswer p used width old tag = .ok bytes) :
    readDataLength tag (inputPart p (used + 4) width) = .ok bytes.size := by
  let input := inputPart p (used + 4) width
  have len : input.length = width := inputPartLength fit
  change readDataLength tag input = _
  unfold bodyAnswer at ok
  split at ok
  · rename_i stream
    have empty : ByteArray.empty = bytes := by
      unfold identifierAnswer at ok
      split at ok
      · exact Except.ok.inj ok
      · contradiction
    rw [← empty, ByteArray.size_empty]
    exact notDataLength _ _ (by rw [stream]; decide)
  · split at ok
    · rename_i high
      have empty := Except.ok.inj ok
      rw [← empty, ByteArray.size_empty]
      exact notDataLength _ _ high
    · rename_i low
      split at ok
      · rename_i compressed
        subst tag
        unfold packedDataAnswer at ok
        split at ok
        · contradiction
        · rename_i notShort
          cases parsed : compressedLength p used width with
          | none => simp only [parsed] at ok; contradiction
          | some result =>
            obtain ⟨n,taken⟩ := result
            have preamble := (lengthReference parsed).1
            have source : input.drop 4 = compressedBytes p used width := by
              change (inputPart p (used + 4) width).drop 4 = inputPart p (used + 8) (width - 4)
              rw [inputPartDrop]
            have nativeRead : readDataLength compressedType input = .ok n := by
              simp [readDataLength, len, notShort, source, preamble, Except.map, Except.mapError]
            rw [nativeRead]
            simp only [parsed] at ok
            split at ok
            · contradiction
            · split at ok
              · contradiction
              · unfold packedResult at ok
                cases decoded : uncompressBlock (packedElements p used (width - 4) taken) n with
                | error why => simp only [decoded, Except.toOption] at ok; contradiction
                | ok payload =>
                  have payloadSize := uncompressSuccessSize decoded
                  simp only [decoded, Except.toOption] at ok
                  have bytesEq := checksumAnswerBytes ok
                  exact congrArg Except.ok (payloadSize.symm.trans (congrArg ByteArray.size bytesEq))
      · rename_i noncompressed
        rw [tagData (by omega) noncompressed]
        unfold rawDataAnswer at ok
        split at ok
        · contradiction
        · rename_i notShort
          have decodedLength : bytes.size = width - 4 := by
            cases result : rawFailure (phaseQuota p old) (width - 4) with
            | some why => simp only [result] at ok; contradiction
            | none =>
              simp only [result] at ok
              have bytesEq := checksumAnswerBytes ok
              rw [← bytesEq]
              have room : used + 8 + (width - 4) ≤ p.bytes.size := by omega
              exact bodySize p room
          simp [readDataLength, uncompressedType, compressedType, len, notShort, decodedLength]

theorem normalizedFirst {tag : UInt8} {used : Nat} :
    ((decide (used = 0)) && tag != streamIdentifierType) = true ↔ used = 0 ∧ tag.toNat ≠ 255 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  exact and_congr_right (fun _ => not_congr ⟨congrArg UInt8.toNat, fun h => UInt8.toNat_inj.mp (show tag.toNat = streamIdentifierType.toNat from h)⟩)

theorem normalizedTag (tag : UInt8) :
    ((tag >= 2) && tag < 0x80) = true ↔ unsupportedTag tag := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, unsupportedTag]
  change (2 ≤ tag.toNat ∧ tag.toNat < 128) ↔ 2 ≤ tag.toNat ∧ tag.toNat ≤ 127
  omega

set_option maxRecDepth 14000 in
theorem nextChunkNative {p : Placement} {used : Nat} {old : ByteArray} {tag a b c : UInt8} {rest : List UInt8}
    (stream : remaining p.bytes used = tag :: a :: b :: c :: rest) :
    let width := (widthWord a b c).toNat
    nextChunk (phaseQuota p old) (decide (used = 0)) (remaining p.bytes used) =
      if used = 0 ∧ tag.toNat ≠ 255 then .error .streamIdentifier else
      if unsupportedTag tag then .error .unskippableChunk else
      if p.bytes.size < used + 4 + width then .error .truncated else
      (bodyAnswer p used width old tag).map (fun bytes =>
        ⟨bytes.size, bytes.data.toList, 4 + width, remaining p.bytes (used + 4 + width)⟩) := by
  let width := (widthWord a b c).toNat
  dsimp only
  rw [stream]
  rw [nextChunk]
  rw [← decodedWidth]
  simp only [normalizedFirst, normalizedTag]
  have lengths := remainingSize p.bytes used
  rw [stream] at lengths
  simp only [List.length_cons] at lengths
  have restFits : rest.length < width ↔ p.bytes.size < used + 4 + width := by omega
  by_cases missing : used = 0 ∧ tag.toNat ≠ 255
  · simp [missing, bind, Except.bind]
  · by_cases unsupported : unsupportedTag tag
    · simp [missing, unsupported, bind, Except.bind]
    · by_cases short : p.bytes.size < used + 4 + width
      · have tooShort := restFits.mpr short
        simp [missing, unsupported, short, tooShort, bind, Except.bind, width]
      · have fit : used + 4 + width ≤ p.bytes.size := Nat.le_of_not_gt short
        have layout := normalizedInput stream width
        have notShort : ¬rest.length < width := by rwa [restFits]
        simp only [missing, unsupported, show ¬p.bytes.size < used + 4 + (widthWord a b c).toNat from short,
          show ¬rest.length < (widthWord a b c).toNat from notShort, ite_false, bind, Except.bind]
        rw [← layout.1, ← layout.2]
        have relevant := bodyAnswerReference (old := old) fit unsupported
        let body := inputPart p (used + 4) width
        change dataReference (phaseQuota p old) tag body = _ at relevant
        unfold dataReference at relevant
        cases answer : bodyAnswer p used width old tag with
        | error why =>
          cases size : readDataLength tag body with
          | error cause =>
            rw [size, answer] at relevant
            change Except.error cause = Except.error why at relevant
            simp only [Except.error.inj relevant, Except.map]
          | ok n =>
            rw [size, answer] at relevant
            by_cases large : maxChunkLength < n
            · simp [large, bind, Except.bind, Except.map] at relevant ⊢
              exact relevant
            · by_cases excess : phaseQuota p old < n
              · simp [large, excess, bind, Except.bind, Except.map] at relevant ⊢
                exact relevant
              · simp only [bind, Except.bind, ite_eq_right large, ite_eq_right excess, Except.map] at relevant
                change (Except.mapError frameRefusal (decodeChunk tag (inputPart p (used + 4) width))) = _ at relevant
                simp [large, excess, relevant, Except.map]
        | ok bytes =>
          have size := bodyAnswerLength fit answer
          rw [size, answer] at relevant
          by_cases large : maxChunkLength < bytes.size
          · simp [large, bind, Except.bind, Except.map] at relevant
          · by_cases excess : phaseQuota p old < bytes.size
            · simp [large, excess, bind, Except.bind, Except.map] at relevant
            · simp only [bind, Except.bind, ite_eq_right large, ite_eq_right excess, Except.map] at relevant
              change (Except.mapError frameRefusal (decodeChunk tag (inputPart p (used + 4) width))) = _ at relevant
              simp [size, large, excess, relevant, Except.map, pure, Except.pure]
              rfl

end Snappy.FrameUncompress.RISCV64
