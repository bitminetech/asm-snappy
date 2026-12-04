import SnappyProofs.CompressBlock.RISCV64BodyDispatch
import SnappyProofs.CompressBlock.RISCV64MatchRound

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event)

set_option maxRecDepth 65536
set_option maxHeartbeats 25000000

/-- A completed block body is determined by linked dispatch choices,
the maximal matching input intervals, and the table slots initialized
and updated by the invocation. -/
inductive BodyPlan (start : Call) (level : Nat) :
    Nat → ByteArray → BodyMode → Memory → ByteArray → List Event → Prop
  | suffix {pending emitted mode before after first}
      (dispatch : DispatchPlan start level mode before after none first) :
      BodyPlan start level pending emitted mode before (suffixEncoded start emitted pending)
        (first ++ suffixTrace start pending emitted.size)
  | matched {pending emitted mode before first position candidate length roundTrace}
      {hitState afterRound : Cursor start} {encoded restTrace}
      (dispatch : DispatchPlan start level mode before hitState.memory (some (position, candidate)) first)
      (prior : candidate < position)
      (round : MatchRound start hitState afterRound emitted level pending position candidate length roundTrace)
      (rest : BodyPlan start level (position + length) (roundEncoded start emitted pending position candidate length)
        (resumeMode start level (position + length) afterRound.memory)
        (refreshedMemory start level (position + length) afterRound.memory) encoded restTrace) :
      BodyPlan start level pending emitted mode before encoded
        (((first ++ roundTrace) ++ resumedTrace start level (position + length) afterRound.memory) ++ restTrace)

/-- Equal public inputs and equal initialized table values yield the
same complete retired trace and exact encoded bytes. -/
theorem BodyPlan.publicAgreement {left right : Call} (le : Entry image left) (re : Entry image right)
    (shared : PublicEq left right) {level : Nat} (valid : level ≤ 6) (large : 17 ≤ left.input.length)
    {pending : Nat} {emitted : ByteArray} {mode : BodyMode}
    {beforeL beforeR : Memory} {bytesL bytesR : ByteArray} {first second : List Event}
    (table : TableValuesAgree left right beforeL beforeR level)
    (a : BodyPlan left level pending emitted mode beforeL bytesL first)
    (b : BodyPlan right level pending emitted mode beforeR bytesR second) :
    first = second ∧ bytesL = bytesR := by
  induction a generalizing beforeR bytesR second with
  | suffix dispatch =>
    cases b with
    | suffix other =>
      obtain ⟨_, trace, _⟩ := dispatch.publicAgreement le re shared valid large table other
      exact ⟨by rw [trace, suffixTrace_public shared], suffixEncoded_public shared _ _⟩
    | matched other _ _ _ =>
      have incompatible := (dispatch.publicAgreement le re shared valid large table other).1
      cases incompatible
  | @matched pending emitted mode before first position candidate length roundTrace hitState afterRound encoded restTrace
      dispatch prior round rest ih =>
    cases b with
    | suffix other =>
      have incompatible := (dispatch.publicAgreement le re shared valid large table other).1
      cases incompatible
    | @matched _ _ _ _ otherTrace positionR candidateR lengthR traceR hitR afterR _ later
        other otherPrior otherRound remainder =>
      obtain ⟨found, head, sameTable⟩ := dispatch.publicAgreement le re shared valid large table other
      have index := Option.some.inj found
      have samePosition := congrArg Prod.fst index
      have sameCandidate := congrArg Prod.snd index
      change position = positionR at samePosition
      change candidate = candidateR at sameCandidate
      subst positionR
      subst candidateR
      obtain ⟨extent, stores, literalOutput⟩ := round.publicAgreement le re shared prior otherRound
      subst lengthR
      have refreshed : TableValuesAgree left right afterRound.memory afterR.memory level := by
        intro i inside
        rw [round.tableRead i inside, otherRound.tableRead i inside]
        exact sameTable i inside
      have validated : ValidTable left afterRound.memory level (position + length) := by
        intro i inside
        have step := round.minLength
        have priorSlot := round.table i inside
        omega
      obtain ⟨nextCase, refresh, nextTable⟩ := resumePlan_public le re shared valid refreshed validated
      have sameMode := resumeMode_public le re shared nextCase
      rw [← sameMode, ← literalOutput] at remainder
      obtain ⟨tail, bytes⟩ := ih nextTable remainder
      exact ⟨by rw [head, stores, refresh, tail], bytes⟩

end Snappy.CompressBlock.RISCV64
