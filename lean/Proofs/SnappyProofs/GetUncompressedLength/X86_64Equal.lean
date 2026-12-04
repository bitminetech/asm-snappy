import SnappyProofs.GetUncompressedLength.X86_64Footprint
import SnappyProofs.ReadLength.X86_64Equal

namespace Snappy.GetUncompressedLength.X86_64

open SnappyProofs
open Snappy.ReadLength.X86_64 (frameView)

private theorem completionFrame {start : Invocation} {mid : Snappy.ReadLength.X86_64.CallState} {steps trace}
    (entry : Entry start) (completion : Completion start mid steps trace) :
    ABI start (finishInvocation start mid) ∧ Effects start (finishInvocation start mid) := by
  have view := completion.abi.1
  simp only [frameView, Prod.mk.injEq] at view
  obtain ⟨_, bp, r12, r13, r14, r15, _, _, dir, xmm, mmx, csr, fs, gs⟩ := view
  have middle : sameMachineFrame (readerStart start).cpu mid.cpu := ⟨bp, r12, r13, r14, r15, dir, xmm, mmx, csr, fs, gs⟩
  obtain ⟨bp, r12, r13, r14, r15, dir, xmm, mmx, csr, fs, gs⟩ :=
    ((setupMachineFrame entry).trans middle).trans completion.frame
  obtain ⟨pc, _, sp, bx⟩ := exitFields entry completion.reference completion.abi completion.callee.2.2.2.1
  exact ⟨⟨pc, sp, bx, bp, r12, r13, r14, r15, dir⟩, ⟨rfl, xmm, mmx, csr, fs, gs⟩⟩

private theorem correct {initial final : Invocation} {steps trace} (reader : Equal Snappy.ReadLength.X86_64.contract)
    (entry : Entry initial) (run : Runs initial final steps trace) :
    steps ≤ 107 ∧ ReferencePost initial final ∧ Footprint initial final trace ∧ ABI initial final ∧ Effects initial final := by
  obtain ⟨mid, leafSteps, leafTrace, rest⟩ := complete reader entry
  obtain ⟨rfl, rfl, rfl⟩ := completionUnique entry run rest
  exact ⟨totalLength rest, postReference entry rest.reference rest.abi rest.callee.2.2.2.1,
    completionFootprint entry rest, completionFrame entry rest⟩

private theorem tracePublic {a b left right : Invocation} {stepsA stepsB traceA traceB}
    (reader : Equal Snappy.ReadLength.X86_64.contract) (entryA : Entry a) (entryB : Entry b) (same : PublicEq a b)
    (runA : Runs a left stepsA traceA) (runB : Runs b right stepsB traceB) : stepsA = stepsB ∧ traceA = traceB := by
  obtain ⟨midA, leafStepsA, leafA, checkedA⟩ := complete reader entryA
  obtain ⟨midB, leafStepsB, leafB, checkedB⟩ := complete reader entryB
  obtain ⟨_, traceA, stepsA⟩ := completionUnique entryA runA checkedA
  obtain ⟨_, traceB, stepsB⟩ := completionUnique entryB runB checkedB
  have leaf := reader.publicTrace (entryForReader entryA) (entryForReader entryB)
    (publicForReader entryA entryB same) checkedA.callee checkedB.callee
  have trace := totalTracePublic same leaf.2
  exact ⟨stepsA.trans ((congrArg List.length trace).trans stepsB.symm), traceA.trans (trace.trans traceB.symm)⟩

private theorem outcome {a b finalA finalB : Invocation} {stepsA stepsB traceA traceB}
    (reader : Equal Snappy.ReadLength.X86_64.contract) (entryA : Entry a) (entryB : Entry b) (same : PublicEq a b)
    (runA : Runs a finalA stepsA traceA) (runB : Runs b finalB stepsB traceB) :
    stepsA = stepsB ∧ traceA = traceB ∧ OutcomeEq finalA finalB := by
  obtain ⟨steps, trace⟩ := tracePublic reader entryA entryB same runA runB
  obtain ⟨_, left, _, abiA, _⟩ := correct reader entryA runA
  obtain ⟨_, right, _, abiB, _⟩ := correct reader entryB runB
  rw [referenceView] at left right
  rw [← publicReference same] at right
  obtain ⟨_, _, _, _, _, _, _, ret⟩ := same
  have pc := abiA.1.trans (ret.trans abiB.1.symm)
  cases declared : SnappyReference.readLength a.place.bytes with
  | none =>
    simp only [declared, Option.map_none] at left right
    refine ⟨steps, trace, left.1.trans right.1.symm, pc, ?_⟩
    intro status
    rw [left.1] at status
    cases status
  | some decoded =>
    obtain ⟨n, used⟩ := decoded
    simp only [declared, Option.map_some] at left right
    refine ⟨steps, trace, left.1.trans right.1.symm, pc, ?_⟩
    intro _
    rw [runA.1, runB.1]
    exact left.2.trans right.2.symm

theorem equalUsingReader (reader : Equal Snappy.ReadLength.X86_64.contract) : Equal contract where
  terminates start entry := by
    obtain ⟨mid, _, trace, known⟩ := complete reader entry
    exact ⟨finishInvocation start mid, (totalTrace start trace).length, totalTrace start trace, known.whole⟩
  correct := correct reader
  publicTrace := tracePublic reader
  isolated := outcome reader

end Snappy.GetUncompressedLength.X86_64

namespace X86_64.snappy_get_uncompressed_length

theorem equal : SnappyProofs.Equal Snappy.GetUncompressedLength.X86_64.contract :=
  Snappy.GetUncompressedLength.X86_64.equalUsingReader X86_64.snappy_read_length.equal

end X86_64.snappy_get_uncompressed_length
