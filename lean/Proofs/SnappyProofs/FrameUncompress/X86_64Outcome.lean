import SnappyProofs.FrameUncompress.X86_64Expected

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)

theorem referenceOutcome {left right first second : Invocation} {n m : Nat} {a b : List (List Access)}
    (same : PublicEq left right) (runA : Runs left first n a) (runB : Runs right second m b)
    (refA : ReferenceAt left first.cpu) (refB : ReferenceAt right second.cpu) : OutcomeEq first second := by
  have formA : first.place = left.place := by rw [runA.1]
  have formB : second.place = right.place := by rw [runB.1]
  have common : SnappyReference.frameUncompress left.place.bytes left.place.length left.place.capacity =
      SnappyReference.frameUncompress right.place.bytes right.place.length right.place.capacity := by rw [same.placement]
  have link := runA.2.2.1.trans (same.returnPC.trans runB.2.2.1.symm)
  have postA := refA.2
  have postB := refB.2
  rw [← common] at postB
  cases result : SnappyReference.frameUncompress left.place.bytes left.place.length left.place.capacity with
  | error why =>
    rw [result] at postA postB
    refine ⟨postA.trans postB.symm, link, fun zero => ?_⟩
    have impossible : BitVec.ofNat 64 why.status ≠ 0#64 := by cases why <;> decide
    exact False.elim (impossible (postA.symm.trans zero))
  | ok decoded =>
    obtain ⟨bytes, consumed⟩ := decoded
    rw [result] at postA postB
    obtain ⟨okA, length, usedA, offsetA, sizeA, bytesA⟩ := postA
    obtain ⟨okB, _, usedB, offsetB, sizeB, bytesB⟩ := postB
    refine ⟨okA.trans okB.symm, link, fun _ => ?_⟩
    rw [show first.place = left.place from formA, show second.place = right.place from formB]
    refine ⟨usedA.trans usedB.symm, offsetA.trans offsetB.symm, sizeA.trans ?_, ?_⟩
    · rw [same.placement]
      exact sizeB.symm
    · intro i bound
      have valid : i < bytes.size := by omega
      exact (bytesA i valid).trans (bytesB i valid).symm

end Snappy.FrameUncompress.X86_64
