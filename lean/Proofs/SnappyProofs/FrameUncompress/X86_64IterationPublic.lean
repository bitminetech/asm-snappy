import SnappyProofs.FrameUncompress.X86_64DataChunkPublic
import SnappyProofs.FrameUncompress.X86_64NonDataPublic
import SnappyProofs.FrameUncompress.X86_64ChunkReference
import SnappyProofs.FrameUncompress.X86_64LoopGate
import SnappyProofs.FrameUncompress.FramedLoop

namespace Snappy.FrameUncompress.X86_64

open Snappy.ReadLength.X86_64 (Access)
open EthLib.Base.ByteOrder (ofLE)

def AfterEnvelopeSchedule (start : Invocation) (used width : Nat) (tag : UInt8)
    (out : ByteArray) (trace : List (List Access)) : Prop :=
  match envelopeRefusal start.place used width tag with
  | some why => trace = refusalEvents start.place.code why
  | none =>
    if tag.toNat ≤ 1 then
      if width < 4 then
        trace = DataGate.checksumWidth.events start.place ++ refusalEvents start.place.code .chunkLength
      else ∃ dataTrace, DataChunkSchedule start (decide (tag.toNat = 0)) used width out dataTrace ∧
        trace = DataGate.checksumWidth.events start.place ++ dataTrace
    else NonDataSchedule start tag used width trace

def IterationSchedule (start : Invocation) (used : Nat) (out : ByteArray)
    (trace : List (List Access)) : Prop :=
  if start.place.bytes.size < used + 4 then trace = gateTrace start.place out.size ++ refusalEvents start.place.code .shortInput
  else match remaining start.place.bytes used with
    | tag :: low :: middle :: high :: _ =>
      let width := ofLE #v[low, middle, high]
      ∃ payloadTrace, AfterEnvelopeSchedule start used width tag out payloadTrace ∧
        trace = gateTrace start.place out.size ++ envelopeEvents start used width tag ++ payloadTrace
    | _ => False

theorem envelopeEventsPublic {left right : Invocation} (same : left.place = right.place)
    (used width : Nat) (tag : UInt8) :
    envelopeEvents left used width tag = envelopeEvents right used width tag := by
  simp only [envelopeEvents, headerEvents, same]

theorem afterEnvelopePublic {left right : Invocation} (leftEntry : Entry left) (rightEntry : Entry right)
    (same : left.place = right.place) {used width : Nat} {tag : UInt8} {out : ByteArray}
    {traceL traceR : List (List Access)}
    (leftPlan : AfterEnvelopeSchedule left used width tag out traceL)
    (rightPlan : AfterEnvelopeSchedule right used width tag out traceR) :
    traceL = traceR := by
  unfold AfterEnvelopeSchedule at leftPlan rightPlan
  have branch : envelopeRefusal left.place used width tag = envelopeRefusal right.place used width tag :=
    congrArg (fun p => envelopeRefusal p used width tag) same
  rw [branch] at leftPlan
  cases decided : envelopeRefusal right.place used width tag with
  | some why =>
    rw [decided] at leftPlan rightPlan
    rw [leftPlan, rightPlan, same]
  | none =>
    rw [decided] at leftPlan rightPlan
    by_cases data : tag.toNat ≤ 1
    · rw [ite_eq_left data] at leftPlan rightPlan
      by_cases short : width < 4
      · rw [ite_eq_left short] at leftPlan rightPlan
        rw [leftPlan, rightPlan, same]
      · rw [ite_eq_right short] at leftPlan rightPlan
        obtain ⟨bodyL, planL, actualL⟩ := leftPlan
        obtain ⟨bodyR, planR, actualR⟩ := rightPlan
        have sameBody := dataChunkPublic leftEntry rightEntry same planL planR
        rw [actualL, actualR, sameBody, same]
    · rw [ite_eq_right data] at leftPlan rightPlan
      exact nonDataPublic same leftPlan rightPlan

theorem iterationPublic {left right : Invocation} (leftEntry : Entry left) (rightEntry : Entry right)
    (same : left.place = right.place) {used : Nat} {out : ByteArray} {traceL traceR : List (List Access)}
    (leftPlan : IterationSchedule left used out traceL) (rightPlan : IterationSchedule right used out traceR) :
    traceL = traceR := by
  unfold IterationSchedule at leftPlan rightPlan
  have size : left.place.bytes.size = right.place.bytes.size := congrArg (·.bytes.size) same
  have stream : remaining left.place.bytes used = remaining right.place.bytes used := by rw [same]
  rw [size, stream] at leftPlan
  by_cases short : right.place.bytes.size < used + 4
  · rw [ite_eq_left short] at leftPlan rightPlan
    rw [leftPlan, rightPlan, same]
  · rw [ite_eq_right short] at leftPlan rightPlan
    cases bytes : remaining right.place.bytes used with
    | nil => rw [bytes] at leftPlan; exact False.elim leftPlan
    | cons tag rest =>
      cases rest with
      | nil => rw [bytes] at leftPlan; exact False.elim leftPlan
      | cons low rest =>
        cases rest with
        | nil => rw [bytes] at leftPlan; exact False.elim leftPlan
        | cons middle rest =>
          cases rest with
          | nil => rw [bytes] at leftPlan; exact False.elim leftPlan
          | cons high rest =>
            rw [bytes] at leftPlan rightPlan
            obtain ⟨bodyL, planL, actualL⟩ := leftPlan
            obtain ⟨bodyR, planR, actualR⟩ := rightPlan
            have equal := afterEnvelopePublic leftEntry rightEntry same planL planR
            rw [actualL, actualR, envelopeEventsPublic same, equal, same]

theorem loopSchedulePublic {stream : ByteArray} {length : Nat}
    {leftChunk rightChunk : ChunkSchedule (List Access)} {leftExit rightExit : List (List Access)}
    (sameExit : leftExit = rightExit)
    (sameChunk : ∀ {used out first second}, leftChunk used out first → rightChunk used out second → first = second)
    (fuel used : Nat) (out : ByteArray) {first second : List (List Access)}
    (leftPlan : loopSchedule stream length leftChunk leftExit fuel used out first)
    (rightPlan : loopSchedule stream length rightChunk rightExit fuel used out second) :
    first = second := by
  induction fuel generalizing used out first second with
  | zero =>
    by_cases full : out.size = length
    · simp only [loopSchedule, ite_eq_left full] at leftPlan rightPlan
      exact leftPlan.trans (sameExit.trans rightPlan.symm)
    · simp only [loopSchedule, ite_eq_right full] at leftPlan rightPlan
      exact sameChunk leftPlan rightPlan
  | succ fuel ih =>
    by_cases full : out.size = length
    · simp only [loopSchedule, ite_eq_left full] at leftPlan rightPlan
      exact leftPlan.trans (sameExit.trans rightPlan.symm)
    · simp only [loopSchedule, ite_eq_right full] at leftPlan rightPlan
      cases packet : nextChunk (length - out.size) (decide (used = 0)) (remaining stream used) with
      | error why =>
        rw [packet] at leftPlan rightPlan
        exact sameChunk leftPlan rightPlan
      | ok decoded =>
        rw [packet] at leftPlan rightPlan
        obtain ⟨a, afterA, firstA, nextA, rfl⟩ := leftPlan
        obtain ⟨b, afterB, firstB, nextB, rfl⟩ := rightPlan
        have sameSuffix := ih (used + decoded.consumed) (out ++ ⟨decoded.decoded.toArray⟩) nextA nextB
        rw [sameChunk firstA firstB, sameSuffix]

end Snappy.FrameUncompress.X86_64
