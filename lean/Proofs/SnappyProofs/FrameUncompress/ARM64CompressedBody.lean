import SnappyProofs.FrameUncompress.ARM64CompressedSchedule
import SnappyProofs.FrameUncompress.ARM64DecodeChunk

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyReference EthLib.Networking.Snappy
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 26000
set_option maxHeartbeats 8500000

private theorem compressedLength (body : List UInt8) :
    readDataLength compressedType body = (if body.length < 4 then .error .chunkLength
      else ((readPreamble (body.drop 4)).map (·.1)).mapError fun _ => .corrupt) := by
  simp only [readDataLength, beq_self_eq_true, Bool.true_or, ite_true]

private theorem matchesParsed {input : List UInt8} {declared taken : Nat}
    (read : SnappyReference.readLength input = some (declared, taken)) :
    readPreamble input = .ok (declared, input.drop taken) := by
  unfold SnappyReference.readLength at read
  cases parsed : readPreamble input with
  | error reason => simp [parsed, Except.toOption] at read
  | ok result =>
    obtain ⟨n, bytes⟩ := result
    simp only [parsed, Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at read
    obtain ⟨rfl, rfl⟩ := read
    rw [← Snappy.FrameUncompress.remainingPreamble parsed]

private theorem missingPreamble {input : List UInt8} (read : SnappyReference.readLength input = none) :
    ∃ error, readPreamble input = .error error := by
  unfold SnappyReference.readLength at read
  cases parsed : readPreamble input with
  | error reason => exact ⟨reason, rfl⟩
  | ok result => simp [parsed, Except.toOption] at read

private theorem corruptBlock {input : List UInt8} {declared : Nat} {why : Refusal}
    (result : uncompressBlock input declared = .error why) : why = .corrupt := by
  unfold uncompressBlock at result
  cases decoded : decompressElements declared input ByteArray.empty input.length with
  | error cause => simpa [decoded, Except.mapError, bind, Except.bind] using result.symm
  | ok bytes =>
    by_cases same : bytes.size = declared
    · simp [decoded, Except.mapError, bind, Except.bind, same] at result
    · simpa [decoded, Except.mapError, bind, Except.bind, same] using result.symm

theorem compressedBody (verified : CalleeProofs) {origin : Invocation} {s : State} {used size : Nat} {out : ByteArray}
    {rest : List UInt8} (entry : Entry origin)
    (head : CheckedHeader origin s used out compressedType size)
    (suffix : rest = (remainingBytes origin used).drop 4) :
    ∃ final count trace, ActualPath origin count trace s final ∧ (∀ earlier, Owned origin earlier trace) ∧
      CompressedSchedule origin used out.size size rest trace ∧
      BodyPost origin final used out size count
        (nextBody (LoopNeed origin out) compressedType size rest) := by
  obtain ⟨mid, n, trace, dispatch, cost, body, dispatchOwned, dispatchTrace⟩ := dispatchBody entry head
  obtain ⟨ready, m, setupEvents, prelude, time, preludeOwned, preludeTrace, phase⟩ := beginDataBody entry body (by decide)
  have first := dispatch.append prelude
  have firstOwned (earlier : List Access) := (dispatchOwned earlier).join (preludeOwned (earlier ++ trace))
  have firstTrace : trace ++ setupEvents = compressedSetupTrace origin used size := by
    have start : trace = sequentialFetch origin.code [40, 41, 42, 43, 44, 45] := by
      simpa only [ite_eq_right (by decide : (compressedType : UInt8) ≠ 255)] using dispatchTrace
    rw [compressedSetupTrace, start, preludeTrace]
  have bodySize := bodyExtent head.fits suffix
  by_cases short : size < 4
  · rw [ite_eq_left short] at phase
    rw [nextBody, compressedLength, bodySize, ite_eq_left short]
    exact ⟨ready, n + m, trace ++ setupEvents, first, firstOwned,
      by simpa only [CompressedSchedule, ite_eq_left short] using firstTrace, by omega, phase⟩
  rw [ite_eq_right short] at phase
  have full : 4 ≤ size := by omega
  let bytes := readChunkBytes origin (used + 8) (size - 4)
  have payloadBytes : (rest.take size).drop 4 = bytes := sourcePayloadBytes head.fits full suffix
  have data : DataAt origin ready used out 0 size := phase
  obtain ⟨mid, p, events, reader, readerTime, readerOwned, readerTrace, parsed⟩ := readCompressedPreamble verified entry data
  have throughReader := first.append reader
  have throughReaderOwned (earlier : List Access) :=
    (firstOwned earlier).join (readerOwned (earlier ++ (trace ++ setupEvents)))
  have readSchedule : (trace ++ setupEvents) ++ events =
      compressedSetupTrace origin used size ++ preambleSchedule origin used bytes := by
    rw [firstTrace, preambleTraceActual entry data readerTrace]
  rw [nextBody, compressedLength, bodySize, ite_eq_right short, payloadBytes]
  change (match SnappyReference.readLength bytes with
    | none => LoopFailure origin mid .corrupt
    | some (declared, taken) => mid.pc = origin.code + 308#64 ∧
        ParsedAt origin mid used out size declared taken bytes) at parsed
  cases header : SnappyReference.readLength bytes with
  | none =>
    rw [header] at parsed
    obtain ⟨reason, err⟩ := missingPreamble header
    rw [err]
    refine ⟨mid, _, _, throughReader, throughReaderOwned, ?_, by omega, parsed⟩
    unfold CompressedSchedule
    rw [ite_eq_right short]
    dsimp only
    rw [show readLength (readChunkBytes origin (used + 8) (size - 4)) = none from header]
    exact readSchedule
  | some result =>
    obtain ⟨declared, taken⟩ := result
    rw [header] at parsed
    have parsedPreamble : readPreamble bytes = .ok (declared, bytes.drop taken) := matchesParsed header
    have referenceHeader : readPreamble ((rest.take size).drop 4) = .ok (declared, bytes.drop taken) :=
      payloadBytes.symm ▸ parsedPreamble
    rw [parsedPreamble]
    change ∃ final count events, ActualPath origin count events s final ∧ (∀ earlier, Owned origin earlier events) ∧
      CompressedSchedule origin used out.size size rest events ∧
      BodyPost origin final used out size count
        (if maxChunkLength < declared then .error .chunkLength
         else if LoopNeed origin out < declared then .error .tooLong
         else ((decodeChunk compressedType (rest.take size)).mapError frameRefusal).map
           (fun decoded => ⟨declared, decoded, 4 + size, rest.drop size⟩))
    obtain ⟨guarded, k, guardAccesses, guard, guardTime, checked, guardOwned, guardTrace⟩ := routeCompressedLimits entry parsed.2 parsed.1
    have throughGuard := throughReader.append guard
    have throughGuardOwned (earlier : List Access) :=
      (throughReaderOwned earlier).join (guardOwned (earlier ++ ((trace ++ setupEvents) ++ events)))
    have limitSchedule : ((trace ++ setupEvents) ++ events) ++ guardAccesses =
        (compressedSetupTrace origin used size ++ preambleSchedule origin used bytes) ++
          compressedGuardTrace origin.code declared := by
      rw [readSchedule, guardTrace]
      rfl
    have refusedSchedule (reject : 65536 < declared ∨ origin.length - out.size < declared) :
        CompressedSchedule origin used out.size size rest (((trace ++ setupEvents) ++ events) ++ guardAccesses) := by
      unfold CompressedSchedule
      rw [ite_eq_right short]
      dsimp only
      rw [show readLength (readChunkBytes origin (used + 8) (size - 4)) = some (declared, taken) from header]
      simp only [ite_eq_left reject]
      exact limitSchedule
    cases checked with
    | rejected why failed how =>
      by_cases large : maxChunkLength < declared
      · rw [ite_eq_left large]
        change 65536 < declared at large
        rw [ite_eq_left large] at how
        subst why
        exact ⟨guarded, _, _, throughGuard, throughGuardOwned, refusedSchedule (.inl large), by omega, failed⟩
      · rw [ite_eq_right large]
        change ¬65536 < declared at large
        rw [ite_eq_right large] at how
        obtain ⟨past, reason⟩ := how
        subst why
        rw [ite_eq_left past]
        exact ⟨guarded, _, _, throughGuard, throughGuardOwned, refusedSchedule (.inr past), by omega, failed⟩
    | accepted live branch limit capacity flags =>
      have denied : ¬maxChunkLength < declared := by change ¬65536 < declared; omega
      have len : declared ≤ origin.length := by omega
      have below : declared ≤ LoopNeed origin out := by unfold LoopNeed; omega
      have notPast : ¬LoopNeed origin out < declared := by omega
      rw [ite_eq_right denied, ite_eq_right notPast,
        Snappy.FrameUncompress.decodeCompressedBody (by rwa [bodySize]) referenceHeader limit]
      obtain ⟨block, q, blockAccesses, decompressed, decompressTime, decompressOwned, blockSchedule, replay⟩ :=
        decodeChunkPayload verified entry live branch capacity
      have executed := throughGuard.append decompressed
      have executedOwned (earlier : List Access) := (throughGuardOwned earlier).join (decompressOwned _)
      have blockReady : PackedTrace origin (used + 8 + taken) (size - 4 - taken) out.size declared
          (bytes.drop taken) (chunkFlags declared (origin.length - out.size)) blockAccesses := by
        rw [flags] at blockSchedule
        exact blockSchedule
      have scheduled {traceAfter : List Access}
          (done : traceAfter = afterElementsTrace origin out.size rest (bytes.drop taken) declared) :
          CompressedSchedule origin used out.size size rest
            (((((trace ++ setupEvents) ++ events) ++ guardAccesses) ++ blockAccesses) ++ traceAfter) := by
        unfold CompressedSchedule
        rw [ite_eq_right short]
        dsimp only
        rw [show readLength (readChunkBytes origin (used + 8) (size - 4)) = some (declared, taken) from header]
        have continues : ¬(65536 < declared ∨ origin.length - out.size < declared) := fun h => h.elim denied notPast
        simp only [ite_eq_right continues]
        exact ⟨blockAccesses, blockReady, by rw [limitSchedule, done, List.append_assoc, List.append_assoc]⟩
      have allowed : (6 * declared + 500) * (size - 4 - taken) ≤ periodCost origin * size := by
        have limit : 6 * declared + 500 ≤ periodCost origin := by unfold periodCost; omega
        apply Nat.mul_le_mul limit
        omega
      change (match uncompressBlock (bytes.drop taken) declared with
        | .error _ => LoopFailure origin block .corrupt
        | .ok chunk => chunk.size = declared ∧ PayloadAt origin block used out chunk size ∧
            StoresChunk origin (24 + out.size) chunk blockAccesses) at replay
      cases decode : uncompressBlock (bytes.drop taken) declared with
      | error cause =>
        rw [decode] at replay
        rw [corruptBlock decode]
        have shape : CompressedSchedule origin used out.size size rest
            ((((trace ++ setupEvents) ++ events) ++ guardAccesses) ++ blockAccesses) := by
          have none : ([] : List Access) = afterElementsTrace origin out.size rest (bytes.drop taken) declared := by
            rw [afterElementsTrace, decode]
          simpa only [List.append_nil] using scheduled none
        exact ⟨block, _, _, executed, executedOwned, shape, by
          change n + m + p + k + q ≤ 200 + periodCost origin * size + 14 * LoopNeed origin out
          omega, replay⟩
      | ok chunk =>
        rw [decode] at replay
        obtain ⟨sizeEq, payload, written⟩ := replay
        let previous := ((trace ++ setupEvents) ++ events) ++ guardAccesses
        have stored : StoresChunk origin (24 + out.size) chunk (previous ++ blockAccesses) := by
          intro i fits
          obtain ⟨w, seen, kind, touches⟩ := written i fits
          exact ⟨w, List.mem_append_right _ seen, kind, touches⟩
        obtain ⟨finish, j, checksumEvents, verify, verifyTime, checksumOwned, good⟩ := checkPayload verified entry payload stored
        obtain ⟨a,b,c,d, checks, digest⟩ := expectedDigest entry head.fits full suffix
        simp only [Except.bind, checks, checksumReference]
        have unpack : (⟨chunk.data.toList.toArray⟩ : ByteArray) = chunk := by cases chunk; simp
        rw [unpack]
        rw [digest] at good
        rw [sizeEq] at verifyTime
        have fullPath := executed.append verify
        have ownership (earlier : List Access) : Owned origin earlier
            ((previous ++ blockAccesses) ++ checksumEvents) := (executedOwned earlier).join
          (by simpa only [previous, List.append_assoc] using checksumOwned.prepend earlier)
        have digestWord := bodyDigestFields full checks
        by_cases matchesDigest : packedHeader a b c d = (maskedCrc chunk).toBitVec
        · rw [ite_eq_left matchesDigest] at good ⊢
          have shape : checksumEvents = afterElementsTrace origin out.size rest (bytes.drop taken) declared := by
            rw [afterElementsTrace, decode]
            change checksumEvents = payloadCheckTrace origin out.size (bodyDigest rest) chunk
            rw [payloadCheckTrace, digestWord, ite_eq_left matchesDigest]
            exact good.2
          refine ⟨finish, _, _, fullPath, ownership, scheduled shape, ?_, ?_, bodyTail suffix, rfl, ?_⟩
          · change n + m + p + k + q + j ≤ 200 + periodCost origin * size + 14 * declared
            omega
          · rw [unpack, sizeEq]
          · change LoopReady origin finish (used + (4 + size)) (out ++ ⟨chunk.data.toList.toArray⟩)
            rw [unpack, ← Nat.add_assoc]
            exact good.1
        · rw [ite_eq_right matchesDigest] at good ⊢
          have shape : checksumEvents = afterElementsTrace origin out.size rest (bytes.drop taken) declared := by
            rw [afterElementsTrace, decode]
            change checksumEvents = payloadCheckTrace origin out.size (bodyDigest rest) chunk
            rw [payloadCheckTrace, digestWord, ite_eq_right matchesDigest, List.append_nil]
            exact good.2
          exact ⟨finish, _, _, fullPath, ownership, scheduled shape, by
            change n + m + p + k + q + j ≤ 200 + periodCost origin * size + 14 * LoopNeed origin out
            omega, good.1⟩

def BodySchedule (origin : Invocation) (used : Nat) (out : ByteArray) (tag : UInt8) (size : Nat)
    (rest : List UInt8) (trace : List Access) : Prop :=
  if tag = streamIdentifierType then trace = identifierBodySchedule origin used size rest else
  if 1 < tag.toNat then trace = sequentialFetch origin.code [40, 41, 42, 43, 44, 45, 113, 114, 115, 116] else
  if tag = compressedType then CompressedSchedule origin used out.size size rest trace
  else trace = rawBodySchedule origin used out.size size rest

theorem allBodySteps (verified : CalleeProofs) {origin : Invocation} (entry : Entry origin) : BodyStep origin (BodySchedule origin) := by
  intro s used out tag size rest head need suffix
  by_cases id : tag = streamIdentifierType
  · subst tag
    obtain ⟨final, count, trace, path, owned, scheduled, body⟩ := identifierBody entry head suffix
    exact ⟨final, count, trace, path, owned, by simpa only [BodySchedule, ite_true] using scheduled, body⟩
  · by_cases above : 1 < tag.toNat
    · obtain ⟨final, count, trace, path, owned, scheduled, body⟩ := skipBody entry head above id suffix
      exact ⟨final, count, trace, path, owned, by simpa only [BodySchedule, ite_eq_right id, ite_eq_left above] using scheduled, body⟩
    · have small : tag = compressedType ∨ tag = uncompressedType := by
        have h : tag.toNat = 0 ∨ tag.toNat = 1 := by omega
        exact h.imp UInt8.toNat_inj.mp UInt8.toNat_inj.mp
      rcases small with rfl | rfl
      · obtain ⟨final, count, trace, path, owned, scheduled, body⟩ := compressedBody verified entry head suffix
        exact ⟨final, count, trace, path, owned, by simpa only [BodySchedule, ite_eq_right id, ite_eq_right above, ite_true] using scheduled, body⟩
      · obtain ⟨final, count, trace, path, owned, scheduled, body⟩ := rawBody verified entry head suffix
        have different : uncompressedType ≠ compressedType := by decide
        exact ⟨final, count, trace, path, owned,
          by simpa only [BodySchedule, ite_eq_right id, ite_eq_right above, ite_eq_right different] using scheduled, body⟩

theorem bodySchedulePublic {l r : Invocation} (same : PublicEq l r) (le : Entry l) (re : Entry r)
    (used : Nat) (out : ByteArray) (tag : UInt8) (size : Nat) (rest : List UInt8) (first second : List Access)
    (a : BodySchedule l used out tag size rest first) (b : BodySchedule r used out tag size rest second) : first = second := by
  unfold BodySchedule at a b
  by_cases id : tag = streamIdentifierType
  · simp only [ite_eq_left id] at a b
    exact a.trans ((identifierBodySchedulePublic same _ _ _).trans b.symm)
  · rw [ite_eq_right id] at a b
    by_cases skip : 1 < tag.toNat
    · simp only [ite_eq_left skip] at a b
      rw [a, b, same.code]
    · rw [ite_eq_right skip] at a b
      by_cases zipped : tag = compressedType
      · rw [ite_eq_left zipped] at a b
        exact compressedSchedulePublic same le re a b
      · rw [ite_eq_right zipped] at a b
        exact a.trans ((rawBodySchedulePublic same _ _ _ _).trans b.symm)

end Snappy.FrameUncompress.ARM64
