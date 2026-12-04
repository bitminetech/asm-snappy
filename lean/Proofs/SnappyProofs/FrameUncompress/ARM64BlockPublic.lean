import SnappyProofs.UncompressBlock.ARM64Expected
import SnappyProofs.UncompressBlock.ARM64MetadataTrace

namespace Snappy.UncompressBlock.ARM64

open Arm64

set_option maxRecDepth 24000
set_option maxHeartbeats 7100000

/-- Only the live entry controls and the four Span words are needed for the
trace comparison, together with the supplied encoded data. -/
theorem completedPublicOfControl {left right leftFinal rightFinal : State}
    {leftSteps rightSteps : Nat} {leftTrace rightTrace : List Access}
    (le : CallEntry left) (re : CallEntry right) (controlled : SameControl 0 left right)
    (spans : spanWords left = spanWords right)
    (encoding : publicEncoding left = publicEncoding right)
    (leftRun : CompletedRun left leftFinal leftSteps leftTrace)
    (rightRun : CompletedRun right rightFinal rightSteps rightTrace) :
    leftSteps = rightSteps ∧ leftTrace = rightTrace := by
  obtain ⟨lEnd, lCount, lEvents, lPath, _, lResult⟩ := replay_decode_call_metadata le
  obtain ⟨rEnd, rCount, rEvents, rPath, _, rResult⟩ := replay_decode_call_metadata re
  have lexit : lEnd.pc = left.readReg64 .lr := lResult.1.trans lPath.traced.preservesAbi.link
  have rexit : rEnd.pc = right.readReg64 .lr := rResult.1.trans rPath.traced.preservesAbi.link
  have outside {start finish : State} (entry : CallEntry start) (returned : finish.pc = start.readReg64 .lr) :
      ¬CodeByte start finish.pc := by
    rw [returned]
    exact entry.linkOutside
  obtain ⟨_, leftCount, leftTraceEq⟩ :=
    leftRun.1.completedUnique lPath.traced (outside le leftRun.2) (outside le lexit)
  obtain ⟨_, rightCount, rightTraceEq⟩ :=
    rightRun.1.completedUnique rPath.traced (outside re rightRun.2) (outside re rexit)
  have base := controlled.pc
  have shared : MetadataRun left.pc rCount rEvents
      (spanWords right ++ (publicEncoding right).flatMap HeaderObservation.words) right rEnd := by
    rw [base]
    exact rPath
  have inputs : spanWords left ++ (publicEncoding left).flatMap HeaderObservation.words =
      spanWords right ++ (publicEncoding right).flatMap HeaderObservation.words := by rw [spans, encoding]
  have positional : ∀ i < 95, left.pc = left.pc + BitVec.ofNat 64 (4 * i) → SameControl i left right := by
    intro i within address
    have scaled : (0#64) = BitVec.ofNat 64 (4 * i) := by
      apply (BitVec.add_right_inj left.pc).mp
      simpa only [BitVec.add_zero] using address
    have zero := congrArg BitVec.toNat scaled
    change 0 = (4 * i) % (2 ^ 64) at zero
    rw [Nat.mod_eq_of_lt (by omega)] at zero
    obtain rfl : i = 0 := by omega
    exact controlled
  have outRight : ¬LocalPC left.pc rEnd.pc := by
    rw [base]
    exact outside re rexit
  obtain ⟨time, trace⟩ := lPath.sameTrace shared inputs base positional lResult.2.1 rResult.2.1
    (outside le lexit) outRight le.linkOutside
  exact ⟨leftCount.trans (time.trans rightCount.symm), leftTraceEq.trans (trace.trans rightTraceEq.symm)⟩

end Snappy.UncompressBlock.ARM64
