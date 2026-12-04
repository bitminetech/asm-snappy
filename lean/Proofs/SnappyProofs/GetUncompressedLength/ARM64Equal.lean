import SnappyProofs.GetUncompressedLength.ARM64Footprint
import SnappyProofs.ReadLength.ARM64Equal

namespace Snappy.GetUncompressedLength.ARM64

open Arm64 SnappyProofs
open Snappy.ReadLength.ARM64 (Event)

private theorem correct_call (reader : Equal Snappy.ReadLength.ARM64.contract)
    {start final : Invocation} {steps : Nat} {trace : List Event}
    (entry : Entry start) (run : Runs start final steps trace) :
    steps ≤ 107 ∧ ReferencePost start final ∧ Footprint start final trace ∧ ABI start final ∧ Effects start final := by
  obtain ⟨bound, ref, abi, effects, code, memory⟩ := completed_core reader entry run
  have fixed := completed_trace reader entry run
  refine ⟨bound, ref, ⟨?_, fun addr outsideOut outsideStack => memory addr outsideStack outsideOut⟩, abi, effects⟩
  intro event member
  have data := invocation_data reader entry (fixed ▸ member)
  exact ⟨code event member, data.1, data.2⟩

private theorem trace_public (reader : Equal Snappy.ReadLength.ARM64.contract)
    {a b endA endB : Invocation} {stepsA stepsB : Nat} {traceA traceB : List Event}
    (left : Entry a) (right : Entry b) (same : PublicEq a b)
    (runA : Runs a endA stepsA traceA) (runB : Runs b endB stepsB traceB) :
    stepsA = stepsB ∧ traceA = traceB := by
  have fixed := invocation_trace_public reader left right same
  have trace := (completed_trace reader left runA).trans (fixed.trans (completed_trace reader right runB).symm)
  exact ⟨runA.2.1.symm.trans ((congrArg List.length trace).trans runB.2.1), trace⟩

private theorem isolated_call (reader : Equal Snappy.ReadLength.ARM64.contract)
    {a b endA endB : Invocation} {stepsA stepsB : Nat} {traceA traceB : List Event}
    (left : Entry a) (right : Entry b) (same : PublicEq a b)
    (runA : Runs a endA stepsA traceA) (runB : Runs b endB stepsB traceB) :
    stepsA = stepsB ∧ traceA = traceB ∧ OutcomeEq endA endB := by
  obtain ⟨length, trace⟩ := trace_public reader left right same runA runB
  obtain ⟨_, oracleA, _, abiA, _⟩ := correct_call reader left runA
  obtain ⟨_, oracleB, _, abiB, _⟩ := correct_call reader right runB
  rw [referencePost_readLength] at oracleA oracleB
  rw [← public_reference same] at oracleB
  obtain ⟨_, _, _, _, _, _, _, _, link⟩ := same
  have continuation := abiA.1.trans (link.trans abiB.1.symm)
  cases verdict : SnappyReference.readLength a.place.bytes with
  | none =>
    simp only [verdict, Option.map_none] at oracleA oracleB
    refine ⟨length, trace, oracleA.1.trans oracleB.1.symm, continuation, ?_⟩
    intro ok
    rw [oracleA.1] at ok
    exact False.elim ((by decide +kernel : (2#64 : Addr) ≠ 0#64) ok)
  | some value =>
    obtain ⟨n, used⟩ := value
    simp only [verdict, Option.map_some] at oracleA oracleB
    refine ⟨length, trace, oracleA.1.trans oracleB.1.symm, continuation, ?_⟩
    intro _
    rw [runA.1, runB.1]
    exact oracleA.2.trans oracleB.2.symm

theorem equal_with_reader (reader : Equal Snappy.ReadLength.ARM64.contract) : Equal contract where
  terminates start entry := by
    obtain ⟨finish, runs, _, _, _, _, _, _⟩ := replay_completed reader entry
    exact ⟨finish, (invocationTrace start).length, invocationTrace start, runs⟩
  correct := correct_call reader
  publicTrace := trace_public reader
  isolated := isolated_call reader

end Snappy.GetUncompressedLength.ARM64

namespace ARM64.snappy_get_uncompressed_length

theorem equal : SnappyProofs.Equal Snappy.GetUncompressedLength.ARM64.contract :=
  Snappy.GetUncompressedLength.ARM64.equal_with_reader ARM64.snappy_read_length.equal

end ARM64.snappy_get_uncompressed_length
