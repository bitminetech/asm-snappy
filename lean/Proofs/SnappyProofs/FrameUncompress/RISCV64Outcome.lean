import SnappyProofs.FrameUncompress.RISCV64Expected

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)

theorem referenceOutcome {left right first second : Invocation} {n m : Nat} {a b : List Event}
    (same : PublicEq left right) (runA : Runs left first n a) (runB : Runs right second m b)
    (refA : ReferenceAt left first) (refB : ReferenceAt right second) : OutcomeEq first second := by
  have common : SnappyReference.frameUncompress left.place.bytes left.place.length left.place.capacity =
      SnappyReference.frameUncompress right.place.bytes right.place.length right.place.capacity := by rw [same.placement]
  have aPC := runA.2.2.2.1.pc
  have bPC := runB.2.2.2.1.pc
  rw [runA.2.2.1] at aPC
  rw [runB.2.2.1] at bPC
  have link := aPC.trans ((congrArg some same.returnPC).trans bPC.symm)
  have postA := refA.2
  have postB := refB.2
  rw [← common] at postB
  cases result : SnappyReference.frameUncompress left.place.bytes left.place.length left.place.capacity with
  | error why =>
    rw [result] at postA postB
    refine ⟨postA.trans postB.symm, link, fun zero => ?_⟩
    have impossible : BitVec.ofNat 64 why.status ≠ 0#64 := by cases why <;> decide
    exact False.elim (impossible (Option.some.inj (postA.symm.trans zero)))
  | ok decoded =>
    obtain ⟨bytes, consumed⟩ := decoded
    rw [result] at postA postB
    obtain ⟨okA, length, usedA, offsetA, sizeA, bytesA⟩ := postA
    obtain ⟨okB, _, usedB, offsetB, sizeB, bytesB⟩ := postB
    refine ⟨okA.trans okB.symm, link, fun _ => ?_⟩
    rw [runA.1, runB.1]
    refine ⟨usedA.trans usedB.symm, offsetA.trans offsetB.symm, sizeA.trans ?_, ?_⟩
    · rw [same.placement]
      exact sizeB.symm
    · intro i bound
      have valid : i < bytes.size := by omega
      exact (bytesA i valid).trans (bytesB i valid).symm

end Snappy.FrameUncompress.RISCV64
