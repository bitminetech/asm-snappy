import SnappyProofs.FrameUncompress.RISCV64FrameReplay

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open Snappy.ReadLength.RISCV64 (Event)

private theorem correctFor {start final : Invocation} {steps : Nat} {trace : List Event}
    (entry : Entry start) (run : Runs start final steps trace)
    (reader : SnappyProofs.Equal Snappy.ReadLength.RISCV64.contract)
    (block : SnappyProofs.Equal blockExpected) :
    steps ≤ expected.bound start ∧ ReferenceAt start final ∧ Footprint start final trace ∧
      ABI start final ∧ Effects start final := by
  obtain ⟨after, replay, done⟩ := executeFrame entry reader block
  obtain ⟨same, time, observed⟩ := Runs.deterministic entry run done.run
  subst steps
  subst trace
  have footprint := traceFootprint after done.ownership
  change final.machine = after.machine at same
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [expected, periodCost] using done.time
  · have valid := done.reference
    simpa only [ReferenceAt, same, finishedCall] using valid
  · unfold Footprint
    rw [same]
    exact footprint
  · unfold ABI
    rw [same]
    exact done.abi
  · unfold Effects
    rw [same]
    exact done.effects

private theorem traceFor {start final : Invocation} {steps : Nat} {trace : List Event}
    (entry : Entry start) (run : Runs start final steps trace)
    (reader : SnappyProofs.Equal Snappy.ReadLength.RISCV64.contract)
    (block : SnappyProofs.Equal blockExpected) :
    publicTrace start.place trace := by
  obtain ⟨_, replay, done⟩ := executeFrame entry reader block
  rw [(Runs.deterministic entry run done.run).2.2]
  exact done.traceEq

theorem proveEqual (reader : SnappyProofs.Equal Snappy.ReadLength.RISCV64.contract)
    (block : SnappyProofs.Equal blockExpected) :
    SnappyProofs.Equal expected := by
  have scheduleAgree {a b x y : Invocation} {n m : Nat} {p q : List Event}
      (ea : Entry a) (eb : Entry b) (same : PublicEq a b)
      (ra : Runs a x n p) (rb : Runs b y m q) : n = m ∧ p = q := by
    have first := traceFor ea ra reader block
    have second := traceFor eb rb reader block
    rw [← same.placement] at second
    have observations := publicTraceUnique a.place first second
    exact ⟨ra.2.1.trans ((congrArg List.length observations).trans rb.2.1.symm), observations⟩
  constructor
  · intro start entry
    obtain ⟨after, trace, result⟩ := executeFrame entry reader block
    exact ⟨finishedCall start after, trace.length, trace, result.run⟩
  · intro start final steps trace entry run
    exact correctFor entry run reader block
  · exact scheduleAgree
  · intro a b x y n m p q ea eb same ra rb
    obtain ⟨time, trace⟩ := scheduleAgree ea eb same ra rb
    have refA := (correctFor ea ra reader block).2.1
    have refB := (correctFor eb rb reader block).2.1
    exact ⟨time, trace, referenceOutcome same ra rb refA refB⟩

end Snappy.FrameUncompress.RISCV64
