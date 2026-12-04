import SnappyProofs.Compress.ARM64Functional
import SnappyProofs.Compress.ARM64PairLoop
import SnappyProofs.Compress.ARM64TraceCount
import SnappyProofs.Compress.ARM64Outcome

namespace Snappy.Compress.ARM64

open Arm64
open Snappy.CompressBlock.ARM64 (spanBytes)

private theorem PublicEq.dispatch {left right : Invocation} (same : PublicEq left right) :
    dispatchSchedule left = dispatchSchedule right := by
  unfold dispatchSchedule
  rw [same.place, same.pc, same.sp]

private theorem PublicEq.initialization {left right : Invocation} (same : PublicEq left right) :
    initializationSchedule left = initializationSchedule right := by
  unfold initializationSchedule outputBody prefixBytes
  rw [same.place, same.pc, same.frame]

private theorem PublicEq.publication {left right : Invocation} (same : PublicEq left right) :
    publishSchedule left.cpu.pc (frameRegion left).base left.place.target.base ++
        stackEpilogue left.cpu.pc (frameRegion left).base =
      publishSchedule right.cpu.pc (frameRegion right).base right.place.target.base ++
        stackEpilogue right.cpu.pc (frameRegion right).base := by
  rw [same.place, same.pc, same.frame]

private theorem PublicEq.refusal {left right : Invocation} (same : PublicEq left right) :
    refusalSchedule left = refusalSchedule right := by
  unfold refusalSchedule
  rw [same.place, same.pc, same.frame]

private theorem Success.same_outcome {left right : Invocation} {finishL finishR : State} {encoded : List UInt8}
    (same : PublicEq left right)
    (a : Success left finishL encoded) (b : Success right finishR encoded) :
    SameOutcome left right finishL finishR := by
  have words : bodyBytes left encoded = bodyBytes right encoded := by
    simp [bodyBytes, prefixBytes, same.place]
  refine ⟨a.status.trans b.status.symm, fun _ => ⟨a.offset.trans b.offset.symm, bodyBytes left encoded,
    a.length, ?_, a.bytes, ?_⟩⟩
  · rw [words]
    exact b.length
  · rw [words]
    exact b.bytes

private theorem refused_outcome {left right : Invocation} {finishL finishR : State}
    (same : PublicEq left right) (rejected : refusal left.place = some .tooLarge ∨ refusal left.place = some .bufferTooSmall)
    (a : Reference left finishL) (b : Reference right finishR) : SameOutcome left right finishL finishR := by
  unfold Reference at a b
  have replay : refusal right.place = refusal left.place := congrArg refusal same.place.symm
  rcases rejected with large | short
  · rw [replay, large] at b
    rw [large] at a
    exact ⟨a.2.1.trans b.2.1.symm, fun no => by rw [a.2.1] at no; cases no⟩
  · rw [replay, short] at b
    rw [short] at a
    exact ⟨a.2.1.trans b.2.1.symm, fun no => by rw [a.2.1] at no; cases no⟩

set_option maxHeartbeats 4500000 in
theorem replay_pair {left right : Invocation} (a : Entry left) (b : Entry right) (same : PublicEq left right) :
    ∃ finishL finishR count trace, Completes left finishL count trace ∧ Completes right finishR count trace ∧
      SameOutcome left right finishL finishR := by
  obtain ⟨frontL, guardsL, logL, _, prefixL, pcL, stateL, traceL⟩ := replay_dispatch a
  obtain ⟨frontR, guardsR, logR, _, prefixR, pcR, stateR, traceR⟩ := replay_dispatch b
  have sameLog : logL = logR := traceL.trans (same.dispatch.trans traceR.symm)
  have sameCount := prefixL.count_eq prefixR sameLog
  rw [← sameLog, ← sameCount] at prefixR
  rcases refusal_facts left.place with ⟨accept, inputFits, scratchFits, outputFits⟩ | rejected
  · have otherAccept : refusal right.place = none := by rwa [← same.place]
    let passes : Accepted left := ⟨inputFits, scratchFits, outputFits⟩
    have other := passes.for_peer same
    obtain ⟨startL, initL, initLogL, _, beginL, loopL, initTraceL⟩ :=
      replay_loop_start a stateL (by simpa [dispatchPC, accept] using pcL) inputFits outputFits
    obtain ⟨startR, initR, initLogR, _, beginR, loopR, initTraceR⟩ :=
      replay_loop_start b stateR (by simpa [dispatchPC, otherAccept] using pcR) other.input other.output
    have logInit : initLogL = initLogR := initTraceL.trans (same.initialization.trans initTraceR.symm)
    have countInit := beginL.count_eq beginR logInit
    rw [← logInit, ← countInit] at beginR
    obtain ⟨endL, endR, encoded, count, trace, chunkL, chunkR, doneL, doneR⟩ :=
      replay_pair_chunks same a b passes loopL loopR
    have legalL : left.place.input.size ≤ EthLib.Networking.Snappy.maxUncompressedLength := by
      change left.place.input.size ≤ 4294967295
      omega
    have legalR : right.place.input.size ≤ EthLib.Networking.Snappy.maxUncompressedLength := by
      rw [← same.place]
      exact legalL
    obtain ⟨finishL, pubLogL, publishL, successL, pubTraceL⟩ := replay_success a doneL legalL outputFits
    obtain ⟨finishR, pubLogR, publishR, successR, pubTraceR⟩ := replay_success b doneR legalR other.output
    have logPub : pubLogL = pubLogR := pubTraceL.trans (same.publication.trans pubTraceR.symm)
    rw [← logPub] at publishR
    have runL := (((wrapper_path prefixL).append (wrapper_path beginL)).append chunkL).append (wrapper_path publishL)
    have runR := (((wrapper_path prefixR).append (wrapper_path beginR)).append chunkR).append (wrapper_path publishR)
    exact ⟨finishL, finishR, _, _, ⟨runL, successL.running, successL.abi.pc⟩,
      ⟨runR, successR.running, successR.abi.pc⟩, successL.same_outcome same successR⟩
  · have otherReject : refusal right.place = some .tooLarge ∨ refusal right.place = some .bufferTooSmall := by
      rwa [← same.place]
    obtain ⟨finishL, tailL, tailTraceL, _, endL, liveL, referenceL, _, abiL, scheduleL⟩ :=
      refusal_finish a stateL pcL rejected
    obtain ⟨finishR, tailR, tailTraceR, _, endR, liveR, referenceR, _, abiR, scheduleR⟩ :=
      refusal_finish b stateR pcR otherReject
    have sameTailLog : tailTraceL = tailTraceR := scheduleL.trans (same.refusal.trans scheduleR.symm)
    have sameTailCount := endL.count_eq endR sameTailLog
    rw [← sameTailLog, ← sameTailCount] at endR
    exact ⟨finishL, finishR, _, _, ⟨wrapper_path (prefixL.append endL), liveL, abiL.pc⟩,
      ⟨wrapper_path (prefixR.append endR), liveR, abiR.pc⟩, refused_outcome same rejected referenceL referenceR⟩

theorem public_completes {left right : Invocation} (a : Entry left) (b : Entry right) (same : PublicEq left right)
    {finishL finishR : State} {countL countR : Nat} {traceL traceR : List Access}
    (runL : Completes left finishL countL traceL) (runR : Completes right finishR countR traceR) :
    countL = countR ∧ traceL = traceR ∧ SameOutcome left right finishL finishR := by
  obtain ⟨x, y, count, trace, cx, cy, eq⟩ := replay_pair a b same
  obtain ⟨rfl, rfl, rfl⟩ := runL.1.deterministic cx.1
      (runL.2.2.symm ▸ a.returnOutside) (cx.2.2.symm ▸ a.returnOutside)
  obtain ⟨rfl, rfl, rfl⟩ := runR.1.deterministic cy.1
      (runR.2.2.symm ▸ b.returnOutside) (cy.2.2.symm ▸ b.returnOutside)
  exact ⟨rfl, rfl, eq⟩

end Snappy.Compress.ARM64
