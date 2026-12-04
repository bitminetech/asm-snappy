import SnappyProofs.FrameUncompress.ARM64Expected

namespace Snappy.FrameUncompress.ARM64

open Arm64

theorem referenceOutcome {left right leftFinal rightFinal : Invocation}
    {n m : Nat} {first second : List Snappy.UncompressBlock.ARM64.Access}
    (same : PublicEq left right)
    (runA : Runs left leftFinal n first) (runB : Runs right rightFinal m second)
    (refA : ReferenceAt left leftFinal.cpu) (refB : ReferenceAt right rightFinal.cpu) :
    OutcomeEq leftFinal rightFinal := by
  have leftOut : leftFinal.output = left.output := by rw [runA.1]
  have rightOut : rightFinal.output = right.output := by rw [runB.1]
  have leftConsumed : leftFinal.consumed = left.consumed := by rw [runA.1]
  have rightConsumed : rightFinal.consumed = right.consumed := by rw [runB.1]
  have leftCount : leftFinal.length = left.length := by rw [runA.1]
  have common : SnappyReference.frameUncompress left.bytes left.length left.capacity =
      SnappyReference.frameUncompress right.bytes right.length right.capacity := by
    rw [same.stream, same.length, same.capacity]
  have link := runA.2.2.1.trans (same.link.trans runB.2.2.1.symm)
  have postA := refA.2
  have postB := refB.2
  rw [← common] at postB
  cases result : SnappyReference.frameUncompress left.bytes left.length left.capacity with
  | error refusal =>
    rw [result] at postA postB
    refine ⟨postA.trans postB.symm, link, ?_⟩
    intro status
    have impossible : BitVec.ofNat 64 refusal.status ≠ 0#64 := by cases refusal <;> decide
    exact False.elim (impossible (postA.symm.trans status))
  | ok decoded =>
    obtain ⟨bytes, consumed⟩ := decoded
    rw [result] at postA postB
    obtain ⟨okA, sizeA, consumedA, offsetA, countA, bytesA⟩ := postA
    obtain ⟨okB, _, consumedB, offsetB, countB, bytesB⟩ := postB
    refine ⟨okA.trans okB.symm, link, fun _ => ?_⟩
    rw [leftOut, rightOut, leftConsumed, rightConsumed, leftCount]
    refine ⟨consumedA.trans consumedB.symm, offsetA.trans offsetB.symm, countA.trans ?_, ?_⟩
    · rw [same.length]
      exact countB.symm
    · intro i within
      have valid : i < bytes.size := by omega
      exact (bytesA i valid).trans (bytesB i valid).symm

end Snappy.FrameUncompress.ARM64
