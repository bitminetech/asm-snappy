import SnappyProofs.GetUncompressedLength.ARM64Continuation
import SnappyProofs.ReadLength.PublicPreamble

namespace Snappy.GetUncompressedLength.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (Event)

private theorem Invocation.eq_of_fields {a b : Invocation} (place : a.place = b.place) (cpu : a.cpu = b.cpu) :
    a = b := by
  cases a
  cases b
  cases place
  cases cpu
  rfl

theorem completed_core (verified : SnappyProofs.Equal Snappy.ReadLength.ARM64.contract)
    {start finish : Invocation} {steps : Nat} {trace : List Event} (entry : Entry start)
    (run : Runs start finish steps trace) : steps ≤ 107 ∧ ReferencePost start finish ∧ ABI start finish ∧
      Effects start finish ∧
      (∀ event ∈ trace, start.place.wrapperCode.contains ⟨event.pc, 4⟩ ∨
        start.place.readerCode.contains ⟨event.pc, 4⟩) ∧
      ∀ address, ¬start.place.stack.contains ⟨address, 1⟩ → ¬start.place.output.contains ⟨address, 1⟩ →
        finish.cpu.mem.cells address = start.cpu.mem.cells address := by
  obtain ⟨canonical, completed, bounded, reference, abi, effects, fetched, frame⟩ :=
    replay_completed verified entry
  obtain ⟨sameTrace, sameMachine⟩ := CompletedTrace.deterministic run.2.2.2 completed.2.2.2
  have same := Invocation.eq_of_fields (run.1.trans completed.1.symm) sameMachine
  subst finish trace
  exact ⟨by rw [← run.2.1]; exact bounded, reference, abi, effects, fetched, frame⟩

theorem public_reference {left right : Invocation} (same : PublicEq left right) :
    SnappyReference.readLength left.place.bytes = SnappyReference.readLength right.place.bytes := by
  have preamble := same.2.2.2.2.2.2.1
  rw [← Snappy.ReadLength.reference_take_five left.place.bytes, preamble,
    Snappy.ReadLength.reference_take_five]

private theorem beforeCall_sp (start : Invocation) : (beforeCall start).cpu.sp = stackBase start.cpu := by
  obtain ⟨_, _, _, _, sp, _⟩ := called_reader_registers start.place.code (prelude start.cpu)
  exact sp.trans (prelude_placement start.cpu).1

private theorem reader_public {left right : Invocation} (a : Entry left) (b : Entry right)
    (same : PublicEq left right) : Snappy.ReadLength.ARM64.publicEq (beforeCall left) (beforeCall right) := by
  obtain ⟨code, _, payload, _, stack, count, bytes, sp, _⟩ := same
  have ⟨_, _, leftLink, _⟩ := reader_arguments_agree a
  have ⟨_, _, rightLink, _⟩ := reader_arguments_agree b
  refine ⟨?_, ?_, payload, ?_, count, bytes, ?_, leftLink.trans ((congrArg (· + 60#64) code).trans rightLink.symm)⟩
  · simp only [beforeCall, readerPlacement, Placement.readerCode, code]
  · simp only [beforeCall, readerPlacement, localSpan, stack]
  · simp only [beforeCall, readerPlacement, localLength, stack]
  · rw [beforeCall_sp, beforeCall_sp, stackBase, stackBase, sp]

theorem invocation_trace_public (verified : SnappyProofs.Equal Snappy.ReadLength.ARM64.contract)
    {left right : Invocation} (l : Entry left) (r : Entry right) (same : PublicEq left right) :
    invocationTrace left = invocationTrace right := by
  have sourced := public_reference same
  have related := reader_public l r same
  obtain ⟨code, header, _, output, _, _, _, sp, _⟩ := same
  have before : invocationPrefix left = invocationPrefix right := by
    simp only [invocationPrefix, preludePublic, stackBase, sp, header]
  have after : invocationTail left = invocationTail right := by
    simp only [invocationTail, stackBase, sp, output, sourced]
  have lEntry := establishes_reader_entry l
  have rEntry := establishes_reader_entry r
  obtain ⟨_, lRun, _⟩ := Snappy.ReadLength.ARM64.callWitness lEntry
  obtain ⟨_, rRun, _⟩ := Snappy.ReadLength.ARM64.callWitness rEntry
  have middle := (verified.publicTrace lEntry rEntry related lRun rRun).2
  simp only [invocationTrace, before, middle, after, code]

theorem completed_trace (verified : SnappyProofs.Equal Snappy.ReadLength.ARM64.contract)
    {start finish : Invocation} {count : Nat} {trace : List Event} (entry : Entry start)
    (run : Runs start finish count trace) : trace = invocationTrace start := by
  obtain ⟨_, canonical, _, _, _, _, _, _⟩ := replay_completed verified entry
  exact (CompletedTrace.deterministic run.2.2.2 canonical.2.2.2).1

end Snappy.GetUncompressedLength.ARM64
