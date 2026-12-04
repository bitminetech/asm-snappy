import SnappyProofs.FrameUncompress.X86_64CompressedReference
import SnappyProofs.FrameUncompress.X86_64DataStart
import SnappyProofs.FrameUncompress.X86_64DataCommit
import SnappyProofs.FrameUncompress.X86_64DataChunkPublic
import SnappyProofs.FrameUncompress.X86_64CommitScopes

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.GetUncompressedLength.X86_64 (readOtherWord)
open EthLib.Networking.Snappy (maskedCrc readPreamble)

def dataResult (p : Placement) (packed : Bool) (body width slack : Nat) :
    Except SnappyReference.Refusal ByteArray :=
  (dataPayload p packed (body + 4) (width - 4) slack).bind fun bytes =>
    if payloadChecksum p body = (maskedCrc bytes).toBitVec then .ok bytes else .error .checksum

private theorem refusedPayload {p : Placement} {packed : Bool} {offset width slack : Nat}
    {why : SnappyReference.Refusal}
    (error : dataPayload p packed offset width slack = .error why) :
    why = .chunkLength ∨ why = .tooLong ∨ why = .corrupt := by
  cases packed
  · unfold dataPayload rawLimitError at error
    simp only [Bool.false_eq_true, ite_false] at error
    by_cases large : 65536 < width
    · exact .inl (by simpa [large, Refusal.reason] using error.symm)
    by_cases short : slack < width
    · exact .inr (.inl (by simpa [large, short, Refusal.reason] using error.symm))
    · simp [large, short] at error
  · change compressedPayload slack (inputPart p offset width) = _ at error
    unfold compressedPayload at error
    cases preamble : readPreamble (inputPart p offset width) with
    | error e => exact .inr (.inr (by simpa [preamble, bind, Except.bind, Except.mapError] using error.symm))
    | ok value =>
      obtain ⟨n, elements⟩ := value
      simp only [preamble, Except.mapError, bind, Except.bind] at error
      unfold compressedLimit at error
      by_cases large : 65536 < n
      · exact .inl (by simpa [large] using error.symm)
      by_cases short : slack < n
      · exact .inr (.inl (by simpa [large, short] using error.symm))
      simp only [large, short, ite_false] at error
      unfold SnappyReference.uncompressBlock at error
      cases decoded : EthLib.Networking.Snappy.decompressElements n elements ByteArray.empty elements.length with
      | error e => exact .inr (.inr (by simpa [decoded, bind, Except.bind, Except.mapError] using error.symm))
      | ok bytes =>
        by_cases exactLen : (bytes.size == n) = true
        · simp [decoded, exactLen, bind, Except.bind, Except.mapError] at error
        · exact .inr (.inr (by simpa [decoded, exactLen, bind, Except.bind, Except.mapError] using error.symm))

private theorem payloadSize {p : Placement} {packed : Bool} {offset width slack : Nat} {bytes : ByteArray}
    (fits : offset + width ≤ p.bytes.size) (value : dataPayload p packed offset width slack = .ok bytes) :
    bytes.size ≤ slack := by
  cases packed
  · change (match rawLimitError width slack with
      | none => Except.ok (rawBytes p offset width)
      | some why => Except.error why.reason) = .ok bytes at value
    unfold rawLimitError at value
    by_cases large : 65536 < width
    · rw [ite_eq_left large] at value
      cases value
    rw [ite_eq_right large] at value
    by_cases short : slack < width
    · rw [ite_eq_left short] at value
      cases value
    rw [ite_eq_right short] at value
    rw [← Except.ok.inj value, rawBytesLength fits]
    omega
  · exact (compressedPayloadLength value).1

structure DataChunkReady (start : Invocation) (s : Cpu) (used width : Nat) (produced : ByteArray) (tag : UInt8) :
    Prop where
  startData : DataStartReady start s (used + 4) width used produced tag
  encodedSize : s.mem.readSize .q (start.place.frameStart + 56#64) = BitVec.ofNat 64 width

set_option maxRecDepth 27000 in
set_option maxHeartbeats 17000000 in
theorem replayDataChunk {start : Invocation} (entry : Entry start) {s : Cpu} {used width : Nat}
    {prior : ByteArray} {tag : UInt8} (ready : DataChunkReady start s used width prior tag) :
    ∃ final trace, Path start.place.code trace s final ∧
      DataChunkSchedule start (decide (tag.toNat = 0)) used width prior trace ∧
      (∀ past, LocalWordWritten start.place 56 past → OwnsRows start.place past trace) ∧
      match dataResult start.place (decide (tag.toNat = 0)) (used + 4) width (start.place.length - prior.size) with
      | .ok bytes => trace.length ≤ 560 * width + 175 + 10 * bytes.size ∧
          LoopCursor start final (used + 4 + width) (prior ++ bytes)
      | .error why => trace.length ≤ 560 * width + 175 + 10 * (start.place.length - prior.size) ∧
          FinishState start final ∧ FinishState.result start final (.error why) := by
  let packed := decide (tag.toNat = 0)
  let body := used + 4
  let slack := start.place.length - prior.size
  let sum := payloadChecksum start.place body
  have front := ready.startData
  obtain ⟨a, head, admitted, aMemory, writeChecksum, stored⟩ := replayDataStart entry front
  obtain ⟨b, bodyTrace, decoded, limit, result, plan⟩ := replayDataBodyDetailed entry admitted
  obtain ⟨bodyOwned, bodyWritten⟩ := dataPayloadOwned entry admitted plan
  let source := start.place.data + BitVec.ofNat 64 body
  have sourceFits : start.place.framedBytes.contains source 4 :=
    inputPartContains entry (offset := body) (by have := front.inputFits; have := front.enough; dsimp [body]; omega)
  have leadScope (past : List (List Access)) :
      OwnsRows start.place past (dataPreludeEvents start.place source ++ bodyTrace) :=
    (dataPreludeScope entry _ sourceFits).append (bodyOwned _)
  have outputFit : 24 + prior.size + slack ≤ start.place.capacity := by
    have := front.outputFits
    have := front.capacity
    dsimp [slack]
    omega
  have aSize : a.mem.readSize .q (start.place.frameStart + 56#64) = BitVec.ofNat 64 width := by
    rw [writeChecksum, readOtherWord _ (localWordsApart entry (l := 56) (r := 40) (by decide) (by decide) (by decide)),
      ready.encodedSize]
  have bSize := (result.outsideWord entry outputFit (offset := 56) (size := .q) (by decide) (by decide)).trans aSize
  have bStored := (result.outsideWord entry outputFit (offset := 40) (size := .d) (by decide) (by decide)).trans stored
  have bMemory := aMemory.retain entry result.cells (by omega : 24 + prior.size ≤ start.place.capacity)
    (LoopMemory.Stability.workRegion entry outputFit result.outside)
  have cursor := admitted.values.keep result.cursor
  have countHead : (dataPreludeEvents start.place (start.place.data + BitVec.ofNat 64 body)).length = 8 := rfl
  have early := head.append decoded
  cases outcome : dataPayload start.place packed (body + 4) (width - 4) slack with
  | error why =>
    have bPC := result.result
    change (match dataPayload start.place packed (body + 4) (width - 4) slack with
      | .ok bytes => Checksum.Setup start b (rawDest start.place prior.size) bytes
      | .error .chunkLength => b.rip = start.place.code + 526#64
      | .error .tooLong => b.rip = start.place.code + 547#64
      | .error _ => b.rip = start.place.code + 498#64) at bPC
    rw [outcome] at bPC
    have phase (refusal : Refusal) (same : refusal.reason = why) (chosen : dataPayloadRefusal why = refusal)
        (pc : b.rip = start.place.code + BitVec.ofNat 64 refusal.offset) :
        ∃ final trace, Path start.place.code trace s final ∧ DataChunkSchedule start packed used width prior trace ∧
          (∀ past, LocalWordWritten start.place 56 past → OwnsRows start.place past trace) ∧
          trace.length ≤ 560 * width + 175 + 10 * slack ∧ FinishState start final ∧
          FinishState.result start final (.error why) := by
      obtain ⟨final, exit, state, reason⟩ := finishRefusal entry refusal pc result.live cursor.stack bMemory
      have n : (refusalEvents start.place.code refusal).length ≤ 2 := by
        cases refusal <;> simp [refusalEvents, Refusal.offset]
      refine ⟨final, _, early.append exit, ?_, ?_, ?_, state, same ▸ reason⟩
      · refine ⟨bodyTrace, plan, ?_⟩
        change _ = dataPreludeEvents start.place (start.place.data + BitVec.ofNat 64 body) ++ bodyTrace ++
          (match dataPayload start.place packed (body + 4) (width - 4) slack with
          | .ok bytes => commitEvents start.place prior bytes sum
          | .error why => refusalEvents start.place.code (dataPayloadRefusal why))
        rw [outcome]
        change _ = _ ++ _ ++ refusalEvents start.place.code (dataPayloadRefusal why)
        rw [chosen]
      · intro past _
        exact (leadScope past).append (refusalScope entry _ refusal)
      · simp only [List.length_append]
        rw [countHead]
        omega
    have selected := refusedPayload outcome
    rcases selected with rfl | rfl | rfl
    · simpa [dataResult, packed, body, slack, outcome, Except.bind] using phase .chunkLength rfl rfl bPC
    · simpa [dataResult, packed, body, slack, outcome, Except.bind] using phase .longOutput rfl rfl bPC
    · simpa [dataResult, packed, body, slack, outcome, Except.bind] using phase .corrupt rfl rfl bPC
  | ok bytes =>
    have setup := result.result
    change (match dataPayload start.place packed (body + 4) (width - 4) slack with
      | .ok bytes => Checksum.Setup start b (rawDest start.place prior.size) bytes
      | .error .chunkLength => b.rip = start.place.code + 526#64
      | .error .tooLong => b.rip = start.place.code + 547#64
      | .error _ => b.rip = start.place.code + 498#64) at setup
    rw [outcome] at setup
    have fits : body + 4 + (width - 4) ≤ start.place.bytes.size := admitted.inputFits
    have small := payloadSize fits outcome
    have payloadOutput : prior.size + bytes.size ≤ start.place.length := by
      have := front.outputFits
      dsimp [slack] at small
      omega
    obtain ⟨final, commit, commitLength, accepted⟩ := replayDataCommit entry (sum := sum)
      ⟨setup, bStored, cursor, bMemory, bSize, front.inputFits, payloadOutput, front.capacity⟩
    refine ⟨final, _, early.append commit, ?_, ?_, ?_⟩
    · refine ⟨bodyTrace, plan, ?_⟩
      change _ = dataPreludeEvents start.place (start.place.data + BitVec.ofNat 64 body) ++ bodyTrace ++
        (match dataPayload start.place packed (body + 4) (width - 4) slack with
        | .ok bytes => commitEvents start.place prior bytes sum
        | .error why => refusalEvents start.place.code (dataPayloadRefusal why))
      rw [outcome]
    · intro past widthStored
      have bytesWritten := (bodyWritten bytes outcome).prepend (past ++ dataPreludeEvents start.place source)
      have checksumWritten : LocalWordWritten start.place 40 (past ++ dataPreludeEvents start.place source) :=
        fun address cover => ((expectedChecksumWritten start.place source) address cover).after
      have continuation := commitScope entry setup ((past ++ dataPreludeEvents start.place source) ++ bodyTrace) sum
        bytesWritten (checksumWritten.extend _) ((widthStored.extend _).extend _)
      exact (leadScope past).append (by simpa only [List.append_assoc] using continuation)
    have ticks : (dataPreludeEvents start.place (start.place.data + BitVec.ofNat 64 body) ++ bodyTrace ++
        commitEvents start.place prior bytes sum).length ≤ 560 * width + 175 + 10 * bytes.size := by
      simp only [List.length_append]
      rw [countHead]
      omega
    change match dataResult start.place packed body width slack with
      | .ok bytes => _ | .error why => _
    unfold dataResult
    rw [outcome]
    simp only [Except.bind]
    by_cases valid : sum = (maskedCrc bytes).toBitVec
    · rw [ite_eq_left valid] at accepted ⊢
      exact ⟨ticks, accepted⟩
    · rw [ite_eq_right valid] at accepted ⊢
      exact ⟨Nat.le_trans ticks (by omega), accepted⟩

end Snappy.FrameUncompress.X86_64
