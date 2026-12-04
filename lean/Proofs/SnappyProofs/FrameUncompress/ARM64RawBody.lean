import SnappyProofs.FrameUncompress.ARM64PayloadChecksum
import SnappyProofs.FrameUncompress.ARM64SourceSlice

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyReference EthLib.Networking.Snappy
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 26000
set_option maxHeartbeats 8200000

private theorem rawLength (body : List UInt8) :
    readDataLength uncompressedType body =
      if body.length < 4 then .error .chunkLength else .ok (body.length - 4) := by
  have separate : (uncompressedType == compressedType) = false := by decide
  simp only [readDataLength, separate, beq_self_eq_true, Bool.false_or, ite_true, Bool.false_eq_true, ite_false]

private theorem rawBodyBytes {origin : Invocation} {used size : Nat} {rest : List UInt8}
    (fits : used + 4 + size ≤ origin.bytes.size) (room : 4 ≤ size)
    (suffix : rest = (remainingBytes origin used).drop 4) :
    (rawChunkBytes origin (used + 8) (size - 4)).data.toList = (rest.take size).drop 4 := by
  rw [sourcePayloadBytes fits room suffix, rawChunkBytes, ByteArray.data_extract, Array.toList_extract]
  simp only [List.extract, readChunkBytes, Nat.add_sub_cancel_left]

def rawBodySchedule (origin : Invocation) (used previous size : Nat) (rest : List UInt8) : List Access :=
  sequentialFetch origin.code [40, 41, 42, 43, 44, 45] ++
    (dataBodyTrace origin used size ++ if size < 4 then [] else
      sequentialFetch origin.code (if 65536 < size - 4 then [53, 54] else [53, 54, 55, 56]) ++
        if 65536 < size - 4 ∨ origin.length - previous < size - 4 then [] else
          rawPayloadTrace origin used previous (size - 4) ++
            payloadCheckTrace origin previous (bodyDigest rest) (rawChunkBytes origin (used + 8) (size - 4)))

theorem rawBodySchedulePublic {left right : Invocation} (same : PublicEq left right)
    (used previous size : Nat) (rest : List UInt8) :
    rawBodySchedule left used previous size rest = rawBodySchedule right used previous size rest := by
  have raw : rawChunkBytes left (used + 8) (size - 4) = rawChunkBytes right (used + 8) (size - 4) := by
    simp only [rawChunkBytes, same.stream]
  simp only [rawBodySchedule, dataBodyTrace, frameRegion, same.code, same.stack, same.data, same.length,
    raw, rawPayloadTracePublic same, payloadCheckTracePublic same]

theorem rawBody (verified : CalleeProofs) {origin : Invocation} {s : State} {used size : Nat} {out : ByteArray}
    {rest : List UInt8} (entry : Entry origin)
    (head : CheckedHeader origin s used out uncompressedType size)
    (suffix : rest = (remainingBytes origin used).drop 4) :
    ∃ final count trace, ActualPath origin count trace s final ∧ (∀ earlier, Owned origin earlier trace) ∧
      trace = rawBodySchedule origin used out.size size rest ∧
      BodyPost origin final used out size count
        (nextBody (LoopNeed origin out) uncompressedType size rest) := by
  obtain ⟨mid, n, trace, dispatch, cost, body, dispatchOwned, dispatchTrace⟩ := dispatchBody entry head
  have dispatchSchedule : trace = sequentialFetch origin.code [40, 41, 42, 43, 44, 45] := by
    simpa only [ite_eq_right (by decide : (uncompressedType : UInt8) ≠ 255)] using dispatchTrace
  obtain ⟨ready, m, more, prelude, time, preludeOwned, preludeTrace, phase⟩ := beginDataBody entry body (by decide)
  have base := dispatch.append prelude
  have baseOwned (previous : List Access) := (dispatchOwned previous).join (preludeOwned (previous ++ trace))
  have bodySize := bodyExtent head.fits suffix
  by_cases short : size < 4
  · rw [ite_eq_left short] at phase
    rw [nextBody, rawLength, bodySize, ite_eq_left short]
    exact ⟨ready, n + m, trace ++ more, base, baseOwned,
      by simp [rawBodySchedule, dispatchSchedule, preludeTrace, short], by omega, phase⟩
  rw [ite_eq_right short] at phase
  have enough : 4 ≤ size := by omega
  have data : DataAt origin ready used out 1 size := phase
  obtain ⟨copy, k, next, guard, guardTime, checked, supplied, guardOwned, guardTrace⟩ := routeRawLimits entry data
  have prefixPath := base.append guard
  have prefixOwned (previous : List Access) := (baseOwned previous).join (guardOwned (previous ++ (trace ++ more)))
  rw [nextBody, rawLength, bodySize, ite_eq_right short]
  change ∃ final count events, ActualPath origin count events s final ∧ (∀ earlier, Owned origin earlier events) ∧
    events = rawBodySchedule origin used out.size size rest ∧
    BodyPost origin final used out size count
      (if maxChunkLength < size - 4 then .error .chunkLength
       else if LoopNeed origin out < size - 4 then .error .tooLong
       else ((decodeChunk uncompressedType (rest.take size)).mapError frameRefusal).map
         (fun decoded => ⟨size - 4, decoded, 4 + size, rest.drop size⟩))
  cases checked with
  | rejected why failed how =>
    by_cases large : maxChunkLength < size - 4
    · rw [ite_eq_left large]
      change 65536 < size - 4 at large
      rw [ite_eq_left large] at how
      subst why
      exact ⟨copy, _, _, prefixPath, prefixOwned,
        by simp [rawBodySchedule, dispatchSchedule, preludeTrace, guardTrace, short, large, List.append_assoc],
        by omega, failed⟩
    · rw [ite_eq_right large]
      change ¬65536 < size - 4 at large
      rw [ite_eq_right large] at how
      obtain ⟨past, status⟩ := how
      subst why
      rw [ite_eq_left past]
      have noRoom : 65536 < size - 4 ∨ origin.length - out.size < size - 4 := Or.inr past
      exact ⟨copy, _, _, prefixPath, prefixOwned,
        by simp only [rawBodySchedule, dispatchSchedule, preludeTrace, guardTrace, ite_eq_right short,
          ite_eq_right large, ite_eq_left noRoom, List.append_nil, List.append_assoc],
        by omega, failed⟩
  | accepted raw within =>
    let chunk := rawChunkBytes origin (used + 8) (size - 4)
    have notLarge : ¬maxChunkLength < size - 4 := by change ¬65536 < size - 4; omega
    have notPast : ¬LoopNeed origin out < size - 4 := by
      have sizeLimit := raw.inOutput
      unfold LoopNeed
      omega
    have fromBody : chunk.data.toList = (rest.take size).drop 4 := rawBodyBytes head.fits enough suffix
    have len : ((rest.take size).drop 4).length = size - 4 := by rw [List.length_drop, bodySize]
    have range : ((rest.take size).drop 4).length ≤ maxChunkLength := by rw [len]; exact within
    rw [ite_eq_right notLarge, ite_eq_right notPast,
      Snappy.FrameUncompress.decodeRawBody (by rwa [bodySize]) range]
    obtain ⟨a,b,c,d, physical, digest⟩ := expectedDigest entry head.fits enough suffix
    have canonicalDigest := bodyDigestFields enough physical
    rw [physical, ← fromBody, checksumReference]
    have sameArray : (⟨List.toArray chunk.data.toList⟩ : ByteArray) = chunk := by
      cases chunk
      simp
    rw [sameArray]
    obtain ⟨crc, q, bytes, transfer, transferTime, extent, payload, written, transferOwned, transferTrace⟩ :=
      copyRawPayload entry raw supplied
    have earlierWritten (previous : List Access) : StoresChunk origin (24 + out.size) chunk (previous ++ bytes) := by
      intro i fits
      obtain ⟨w, inCopy, kind, lane⟩ := written i fits
      exact ⟨w, List.mem_append_right _ inCopy, kind, lane⟩
    obtain ⟨finish, j, tail, endPath, endTime, checksumOwned, result⟩ :=
      checkPayload verified entry payload (earlierWritten ((trace ++ more) ++ next))
    have selected := (prefixPath.append transfer).append endPath
    have ownership (previous : List Access) :=
      ((prefixOwned previous).join (transferOwned (previous ++ ((trace ++ more) ++ next)))).join
        (by simpa only [List.append_assoc] using checksumOwned.prepend previous)
    rw [digest] at result
    have amount : chunk.size = size - 4 := extent
    rw [amount] at endTime
    have scheduled {last : List Access} (matchSchedule : last = payloadCheckTrace origin out.size (bodyDigest rest) chunk) :
        (((trace ++ more) ++ next) ++ bytes) ++ last = rawBodySchedule origin used out.size size rest := by
      unfold rawBodySchedule
      rw [dispatchSchedule, preludeTrace, guardTrace, transferTrace, matchSchedule, ite_eq_right short]
      have accepted : ¬(65536 < size - 4 ∨ origin.length - out.size < size - 4) := by
        exact fun h => h.elim notLarge (by simpa only [LoopNeed] using notPast)
      rw [ite_eq_right accepted]
      simp only [List.append_assoc, chunk]
    by_cases good : packedHeader a b c d = (maskedCrc chunk).toBitVec
    · rw [ite_eq_left good] at result ⊢
      have tailSchedule : tail = payloadCheckTrace origin out.size (bodyDigest rest) chunk := by
        rw [payloadCheckTrace, canonicalDigest, ite_eq_left good]
        exact result.2
      refine ⟨finish, _, _, selected, ownership, scheduled tailSchedule, ?_, ?_, bodyTail suffix, rfl, ?_⟩
      · change n + m + k + q + j ≤ 200 + periodCost origin * size + 14 * (size - 4)
        omega
      · rw [sameArray, amount]
      · change LoopReady origin finish (used + (4 + size)) (out ++ ⟨chunk.data.toList.toArray⟩)
        rw [sameArray, ← Nat.add_assoc]
        exact result.1
    · rw [ite_eq_right good] at result ⊢
      have quota : size - 4 ≤ LoopNeed origin out := by omega
      have tailSchedule : tail = payloadCheckTrace origin out.size (bodyDigest rest) chunk := by
        rw [payloadCheckTrace, canonicalDigest, ite_eq_right good, List.append_nil]
        exact result.2
      exact ⟨finish, _, _, selected, ownership, scheduled tailSchedule, by
        change n + m + k + q + j ≤ 200 + periodCost origin * size + 14 * LoopNeed origin out
        omega, result.1⟩

end Snappy.FrameUncompress.ARM64
