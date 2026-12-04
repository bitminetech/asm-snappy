import SnappyProofs.UncompressBlock.ARM64Expected
import SnappyProofs.UncompressBlock.ARM64MetadataTrace

namespace Snappy.UncompressBlock.ARM64

open Arm64

private theorem layout_values {initial final : State} (entry : CallEntry initial)
    (layout : ResultLayout initial final) :
    exposedOutputBase final = outputBase initial ∧ exposedOutputSize final = outputSize initial := by
  refine ⟨layout.1, ?_⟩
  unfold exposedOutputSize
  rw [layout.1, layout.2]
  simpa using span_distance (outputBase initial) (before := 0) (after := outputSize initial)
    (by omega) (by have extent := entry.outputExtent; omega)

private theorem public_completed {left right leftFinal rightFinal : State}
    {leftSteps rightSteps : Nat} {leftTrace rightTrace : List Access}
    (leftEntry : CallEntry left) (rightEntry : CallEntry right)
    (same : PublicEquivalent left right)
    (leftRun : CompletedRun left leftFinal leftSteps leftTrace)
    (rightRun : CompletedRun right rightFinal rightSteps rightTrace) :
    leftSteps = rightSteps ∧ leftTrace = rightTrace := by
  obtain ⟨leftOut, leftSize, leftEvents, lrun, _, lresult⟩ := replay_decode_call_metadata leftEntry
  obtain ⟨rightOut, rightSize, rightEvents, rrun, _, rresult⟩ := replay_decode_call_metadata rightEntry
  have leftReturns : leftOut.pc = left.readReg64 (.gpr 30) :=
    lresult.1.trans lrun.traced.preservesAbi.link
  have rightReturns : rightOut.pc = right.readReg64 (.gpr 30) :=
    rresult.1.trans rrun.traced.preservesAbi.link
  have outside {initial final : State} (entry : CallEntry initial)
      (returned : final.pc = initial.readReg64 (.gpr 30)) : ¬ CodeByte initial final.pc := by
    rw [returned]
    exact entry.linkOutside
  obtain ⟨_, leftSizeEq, leftTraceEq⟩ :=
    leftRun.1.completedUnique lrun.traced (outside leftEntry leftRun.2) (outside leftEntry leftReturns)
  obtain ⟨_, rightSizeEq, rightTraceEq⟩ :=
    rightRun.1.completedUnique rrun.traced (outside rightEntry rightRun.2) (outside rightEntry rightReturns)
  have rrunLeft : MetadataRun left.pc rightSize rightEvents
      (spanWords right ++ (publicEncoding right).flatMap HeaderObservation.words) right rightOut := by
    rw [same.code]
    exact rrun
  have sameWordStream : spanWords left ++ (publicEncoding left).flatMap HeaderObservation.words =
      spanWords right ++ (publicEncoding right).flatMap HeaderObservation.words := by
    rw [same.spans, same.encoding]
  have controls : ∀ site < 95, left.pc = left.pc + BitVec.ofNat 64 (4 * site) → SameControl site left right := by
    intro site _ _
    refine ⟨same.code, same.flags, ?_⟩
    intro register _
    cases register <;> simp [State.readReg64, same.registers, same.stack]
  have rightOutside : ¬ LocalPC left.pc rightOut.pc := by
    rw [same.code]
    exact outside rightEntry rightReturns
  obtain ⟨stepsEq, traceEq⟩ := lrun.sameTrace rrunLeft sameWordStream same.code controls
    lresult.2.1 rresult.2.1 (outside leftEntry leftReturns) rightOutside leftEntry.linkOutside
  exact ⟨leftSizeEq.trans (stepsEq.trans rightSizeEq.symm), leftTraceEq.trans (traceEq.trans rightTraceEq.symm)⟩

private theorem isolated_completed {left right leftFinal rightFinal : State}
    {leftSteps rightSteps : Nat} {leftTrace rightTrace : List Access}
    (leftEntry : CallEntry left) (rightEntry : CallEntry right)
    (same : ProtectedEqual left right)
    (leftRun : CompletedRun left leftFinal leftSteps leftTrace)
    (rightRun : CompletedRun right rightFinal rightSteps rightTrace) :
    leftSteps = rightSteps ∧ leftTrace = rightTrace ∧ outcomeEqual leftFinal rightFinal := by
  obtain ⟨stepsEq, traceEq, statusEq, outputEq⟩ :=
    completed_isolated leftEntry rightEntry same leftRun rightRun
  refine ⟨stepsEq, traceEq, statusEq, ?_⟩
  intro success
  have leftOutput := (completed_correct leftEntry leftRun).2.1.2.2.2.2
  have rightOutput := (completed_correct rightEntry rightRun).2.1.2.2.2.2
  rw [← same.reference] at rightOutput
  cases answer : reference left with
  | error err =>
    rw [answer] at leftOutput
    rw [leftOutput] at success
    cases success
  | ok output =>
    rw [answer] at leftOutput rightOutput
    obtain ⟨leftBase, leftBound⟩ := layout_values leftEntry leftOutput.2.2.2
    obtain ⟨rightBase, rightBound⟩ := layout_values rightEntry rightOutput.2.2.2
    refine ⟨leftBound.trans (same.outputSize.trans rightBound.symm),
      leftBase.trans (same.outputBase.trans rightBase.symm), ?_⟩
    intro index within
    rw [leftBase, rightBase]
    exact outputEq success index (by rwa [leftBound] at within)

/-- The exact linked ARM64 decoder satisfies the callable core baseline,
including data ownership, public metadata trace, and memory isolation. -/
theorem _root_.ARM64.snappy_uncompress_block.equal :
    SnappyProofs.Equal Snappy.UncompressBlock.ARM64.expected := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro initial entry
    obtain ⟨final, steps, trace, execution, _, _, _⟩ := complete_execution entry
    exact ⟨final, steps, trace, execution⟩
  · intro initial final steps trace entry execution
    obtain ⟨bound, reference, abi⟩ := completed_correct entry execution
    exact ⟨bound, reference, ⟨completed_owned_trace entry execution, reference.2.2.1⟩,
      abi, abi.stable, reference.2.2.2.1⟩
  · exact public_completed
  · exact isolated_completed

end Snappy.UncompressBlock.ARM64
