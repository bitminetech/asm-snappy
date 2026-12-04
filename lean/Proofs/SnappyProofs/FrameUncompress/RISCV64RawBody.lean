import SnappyProofs.FrameUncompress.RISCV64Schedule
import SnappyProofs.FrameUncompress.RISCV64DataPrelude
import SnappyProofs.FrameUncompress.RISCV64Cost

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open Snappy.ReadLength.RISCV64 (Event)
open Snappy.UncompressBlock.RISCV64 (PrefixCovered)
open SnappyProofs.RISCV64Scalar

attribute [local irreducible] checksumAnswer

theorem rawGateOwned {start : Invocation} (entry : Entry start) (prior : List Event) (len : Nat) :
    Owned start.place prior (rawGateTrace start.place len) := by
  unfold rawGateTrace
  refine Owned.cons (wrapperFetch entry _ (by decide)) ?_
  refine Owned.cons (wrapperFetch entry _ (by decide)) ?_
  split
  · exact emptyOwned _ _
  · exact wrapperFetch entry _ (by decide)

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 50000 in
theorem replayRawBody {start : Invocation} (entry : Entry start)
    {origin before : Cursor start} {used width : Nat} {old : ByteArray}
    (ready : DataPrelude start origin before used width old 214)
    (past : List Event) (digest : StackWritten start.place past 14) :
    ∃ next : Cursor start,
      Path start.place.code (rawDataTrace start.place used width old) before.machine next.machine ∧
      Owned start.place past (rawDataTrace start.place used width old) ∧
      AfterBody start next (used + 4 + width) old
        (rawDataAnswer start.place used width (phaseQuota start.place old)) ∧
      (rawDataTrace start.place used width old).length ≤ 7 * width +
        11 * answerCharge (phaseQuota start.place old) (rawDataAnswer start.place used width (phaseQuota start.place old)) + 53 := by
  let p := start.place
  let len := width - 4
  have short : ¬width < 4 := Nat.not_lt.mpr ready.checksumSize
  have fits := ready.available
  obtain ⟨copied, run, word, phase⟩ := rawPhase entry ready
  have gate := rawGateOwned entry past len
  let failure := rawFailure (phaseQuota p old) len
  have failed : rawFailure (phaseQuota start.place old) (width - 4) = failure := rfl
  cases result : failure with
  | some why =>
    rw [failed, result] at phase
    have trace : rawDataTrace p used width old = rawGateTrace p len := by
      unfold rawDataTrace rawPhaseTrace
      change _ ++ (if failure.isSome then [] else _) ++ (if failure.isSome then [] else _) = _
      simp only [result, Option.isSome_some, ite_true, List.append_nil]
      exact congrArg (rawGateTrace p) (show width - 4 = len from rfl)
    have path : Path p.code (rawDataTrace p used width old) before.machine copied.machine := by
      rw [trace]
      unfold rawPhaseTrace at run
      change Path p.code (_ ++ (if failure.isSome then [] else _)) before.machine copied.machine at run
      simpa only [result, Option.isSome_some, ite_true, List.append_nil] using run
    have answer : rawDataAnswer p used width (phaseQuota p old) = .error why := by
      unfold rawDataAnswer
      rw [ite_eq_right short]
      rw [failed, result]
    refine ⟨copied, path, trace.symm ▸ gate, answer.symm ▸ phase, ?_⟩
    have cost := rawPhaseCost p used old len
    have shorter : rawPhaseTrace p used old len = rawGateTrace p len := by
      unfold rawPhaseTrace
      change _ ++ (if failure.isSome then [] else _) = _
      simp only [result, Option.isSome_some, ite_true, List.append_nil]
    rw [trace, ← shorter]
    have lenBound : len ≤ width := Nat.sub_le _ _
    omega
  | none =>
    rw [failed, result] at phase
    have notLarge : ¬65536 < len := by
      intro huge
      simp [failure, rawFailure, huge] at result
    have allowed : ¬phaseQuota p old < len := by
      intro excessive
      simp [failure, rawFailure, notLarge, excessive] at result
    have outLen := ready.layout.regs.outputBound
    have enough := ready.layout.enough
    have destination : 24 + old.size + len ≤ p.outputBytes.size := by
      change _ ≤ max 8 start.place.capacity
      change ¬start.place.length - old.size < len at allowed
      omega
    have source : used + 8 + len ≤ p.bytes.size := by change used + 8 + (width - 4) ≤ start.place.bytes.size; omega
    let copies := rawPayloadTrace p (used + 8) (24 + old.size) len
    have prior : Owned p past (rawGateTrace p len ++ copies) :=
      gate.append (rawPayloadOwned entry _ _ _ source destination _).1
    have cover := (rawPayloadOwned entry _ _ _ source destination (past ++ rawGateTrace p len)).2
    have slots := rawDescriptorWritten p (used + 8) (24 + old.size) len
    have afterCopy : Path p.code (rawGateTrace p len ++ copies) before.machine copied.machine := by
      unfold rawPhaseTrace at run
      change Path p.code (_ ++ (if failure.isSome then [] else _)) before.machine copied.machine at run
      simpa only [result, Option.isSome_none, Bool.false_eq_true, ite_false] using run
    have payloadSize := bodySize p source
    have temporal : PrefixCovered (p.output + BitVec.ofNat 64 (24 + old.size))
        (past ++ (rawGateTrace p len ++ copies)) (bodyBytes p (used + 8) len).size := by
      rw [payloadSize]
      exact fun i small => (cover i small).prepend.prepend
    obtain ⟨next, path, owns, answer⟩ := replayChecksumPhase (used := used) (width := width) (old := old) (chunk := bodyBytes p (used + 8) len) entry copied phase word fits
      (past ++ (rawGateTrace p len ++ copies)) slots.1.prepend.prepend slots.2.prepend.prepend digest.extend temporal
    have trace : rawDataTrace p used width old =
        (rawGateTrace p len ++ copies) ++ checksumPhaseTrace p used old.size (bodyBytes p (used + 8) len) := by
      unfold rawDataTrace rawPhaseTrace
      change (_ ++ (if failure.isSome then [] else _)) ++ (if failure.isSome then [] else _) = _
      rw [result]
      rfl
    have finalAnswer : rawDataAnswer p used width (phaseQuota p old) =
        checksumAnswer start.place used (bodyBytes p (used + 8) len) := by
      unfold rawDataAnswer
      rw [ite_eq_right short]
      rw [failed, result]
    refine ⟨next, ?_, ?_, ?_, ?_⟩
    · rw [trace]
      exact afterCopy.append path
    · rw [trace]
      exact prior.append owns
    · change AfterBody start next (used + 4 + width) old (rawDataAnswer p used width (phaseQuota p old))
      rw [finalAnswer]
      exact answer
    · have lenBound : len ≤ width := Nat.sub_le _ _
      have cost := rawPhaseCost p used old len
      have tail := verifyCost p used old.size (bodyBytes p (used + 8) len)
      have exactPhase : rawPhaseTrace p used old len = rawGateTrace p len ++ copies := by
        unfold rawPhaseTrace
        change _ ++ (if failure.isSome then [] else _) = _
        rw [result]
        rfl
      rw [trace, List.length_append, ← exactPhase, finalAnswer]
      rw [payloadSize] at tail
      unfold checksumAnswer
      have time : (rawPhaseTrace p used old len).length +
          (checksumPhaseTrace p used old.size (bodyBytes p (used + 8) len)).length ≤
          7 * len + 11 * len + 53 := Nat.le_trans (Nat.add_le_add cost tail) (by omega)
      split
      · rw [answerCharge, payloadSize]
        exact Nat.le_trans time (by omega)
      · rw [answerCharge]
        have enough : len ≤ phaseQuota start.place old := Nat.le_of_not_gt allowed
        exact Nat.le_trans time (by omega)

end Snappy.FrameUncompress.RISCV64
