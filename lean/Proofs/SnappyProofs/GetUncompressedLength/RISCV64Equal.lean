import SnappyProofs.GetUncompressedLength.RISCV64Footprint
import SnappyProofs.GetUncompressedLength.RISCV64Reference
import SnappyProofs.ReadLength.RISCV64Equal

noncomputable section

namespace Snappy.GetUncompressedLength.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)

theorem matchesCompleted {start final : Invocation} {steps : Nat} {trace : List Event}
    (entry : Entry start) (executed : Runs start final steps trace)
    {ready decoded finish : Cursor start} {readerSteps : Nat} {readerTrace : List Event}
    (completed : Completed start ready decoded finish readerSteps readerTrace) :
    final = finalInvocation start finish ∧ trace = fullTrace start readerTrace := by
  have same := executed.2.2.2.unique entry.geometry completed.executed.2.2.2
    executed.2.2.1 completed.executed.2.2.1 entry.returnOutside.1 entry.returnOutside.2
  exact ⟨executed.1.trans (congrArg (fun machine => {start with machine}) same.1), same.2⟩

theorem completedCorrect (reader : SnappyProofs.Equal Snappy.ReadLength.RISCV64.contract)
    {start final : Invocation} {steps : Nat} {trace : List Event}
    (entry : Entry start) (executed : Runs start final steps trace) :
    steps ≤ 117 ∧ ResultPost start final ∧ Footprint start final trace ∧ ABI start final ∧
      Effects start final := by
  obtain ⟨ready, decoded, finish, readerSteps, readerTrace, completed⟩ := complete reader entry
  obtain ⟨rfl, rfl⟩ := matchesCompleted entry executed completed
  refine ⟨executed.2.1 ▸ completed.bounded, completeReference entry completed, completeFootprint entry completed,
    completed.abi, ⟨finish.system, ?_⟩⟩
  intro otherSteps otherTrace otherRun
  rw [(matchesCompleted entry otherRun completed).2]
  exact traceNonconflict entry (completeFootprint entry completed).1

theorem readerPublic {left right : Invocation} {a : Cursor left} {b : Cursor right}
    (av : a.cpu = beforeReaderCPU left) (bv : b.cpu = beforeReaderCPU right) (pub : PublicEq left right) :
    Snappy.ReadLength.RISCV64.publicEq (readerInvocation a) (readerInvocation b) := by
  obtain ⟨code, _, payload, _, stack, size, preamble, _⟩ := pub
  have stackAt (offset : Nat) : left.place.stackAt offset = right.place.stackAt offset := by
    simp only [Placement.stackAt, stack]
  refine ⟨?_, ?_, payload, ?_, size, preamble, ?_⟩
  · exact congrArg (fun base => base + readerDelta) code
  · exact congrArg (fun base => (⟨base, 16⟩ : Snappy.ReadLength.RISCV64.Region)) (stackAt 80)
  · exact congrArg (fun base => (⟨base, 16⟩ : Snappy.ReadLength.RISCV64.Region)) (stackAt 96)
  · change a.cpu.reg 1#5 = b.cpu.reg 1#5
    rw [av, bv, (readerRegisters left).2.2.2.2.1, (readerRegisters right).2.2.2.2.1, code]

theorem tracePublic (reader : SnappyProofs.Equal Snappy.ReadLength.RISCV64.contract)
    {left right leftFinal rightFinal : Invocation} {leftSteps rightSteps : Nat} {leftTrace rightTrace : List Event}
    (le : Entry left) (re : Entry right) (pub : PublicEq left right)
    (lr : Runs left leftFinal leftSteps leftTrace) (rr : Runs right rightFinal rightSteps rightTrace) :
    leftSteps = rightSteps ∧ leftTrace = rightTrace := by
  obtain ⟨a, aReturned, af, childStepsA, childTraceA, completedA⟩ := complete reader le
  obtain ⟨b, bReturned, bf, childStepsB, childTraceB, completedB⟩ := complete reader re
  obtain ⟨_, traceA⟩ := matchesCompleted le lr completedA
  obtain ⟨_, traceB⟩ := matchesCompleted re rr completedB
  have childEntryA := callEntryReady le a completedA.setupCPU completedA.setupMemory
  have childEntryB := callEntryReady re b completedB.setupCPU completedB.setupMemory
  obtain ⟨_, inner⟩ := reader.publicTrace childEntryA childEntryB
    (readerPublic completedA.setupCPU completedB.setupCPU pub) completedA.reader.actual completedB.reader.actual
  have ref := publicReadLength pub
  obtain ⟨code, header, _, output, stack, _, _, _⟩ := pub
  have saveEvents : frameSaveEvent left.place = frameSaveEvent right.place := by
    funext index
    simp only [frameSaveEvent, Placement.stackAt, code, stack]
  have restoreEvents : restoreEvent left.place = restoreEvent right.place := by
    funext index
    simp only [restoreEvent, Placement.stackAt, code, stack]
  have trace : leftTrace = rightTrace := by
    rw [traceA, traceB]
    simp only [fullTrace, beforeReaderTrace, setupTrace, returnTrace, saveEvents, restoreEvents,
      publishTrace, Placement.stackAt, code, header, output, stack, inner, ref]
  exact ⟨lr.2.1.symm.trans ((congrArg List.length trace).trans rr.2.1), trace⟩

theorem outcomesPublic {left right leftFinal rightFinal : Invocation} {leftSteps rightSteps : Nat}
    {leftTrace rightTrace : List Event} (pub : PublicEq left right)
    (lr : Runs left leftFinal leftSteps leftTrace) (rr : Runs right rightFinal rightSteps rightTrace)
    (lpost : ResultPost left leftFinal) (rpost : ResultPost right rightFinal) : OutcomeEq leftFinal rightFinal := by
  have refs := publicReadLength pub
  have leftOption : (SnappyReference.getUncompressedLength ⟨left.place.bytes.toArray⟩).toOption =
      (SnappyReference.getUncompressedLength ⟨right.place.bytes.toArray⟩).toOption := by
    rw [referenceOption left, referenceOption right, refs]
  have ret := lr.2.2.1.trans ((congrArg some pub.2.2.2.2.2.2.2).trans rr.2.2.1.symm)
  have sameLeft := congrArg Invocation.place lr.1
  have sameRight := congrArg Invocation.place rr.1
  have identicalOutput : leftFinal.place.output = left.place.output ∧ rightFinal.place.output = right.place.output :=
    ⟨congrArg Placement.output sameLeft, congrArg Placement.output sameRight⟩
  unfold ResultPost at lpost rpost
  cases lref : SnappyReference.getUncompressedLength ⟨left.place.bytes.toArray⟩ with
  | error a =>
    cases rref : SnappyReference.getUncompressedLength ⟨right.place.bytes.toArray⟩ with
    | error b =>
      rw [lref] at lpost
      rw [rref] at rpost
      exact ⟨lpost.1.trans rpost.1.symm, ret, fun ok => by rw [lpost.1] at ok; contradiction⟩
    | ok b => simp [lref, rref, Except.toOption] at leftOption
  | ok a =>
    cases rref : SnappyReference.getUncompressedLength ⟨right.place.bytes.toArray⟩ with
    | error b => simp [lref, rref, Except.toOption] at leftOption
    | ok b =>
      have same : a = b := by simpa only [lref, rref, Except.toOption, Option.some.injEq] using leftOption
      subst b
      rw [lref] at lpost
      rw [rref] at rpost
      refine ⟨lpost.1.trans rpost.1.symm, ret, fun _ i small => ?_⟩
      rw [identicalOutput.1, identicalOutput.2, lpost.2 i small, rpost.2 i small]

theorem equalUsingReader (reader : SnappyProofs.Equal Snappy.ReadLength.RISCV64.contract) :
    SnappyProofs.Equal contract where
  terminates := by
    intro start entry
    obtain ⟨_, _, final, _, trace, completed⟩ := complete reader entry
    exact ⟨finalInvocation start final, (fullTrace start trace).length, fullTrace start trace, completed.executed⟩
  correct := completedCorrect reader
  publicTrace := tracePublic reader
  isolated := by
    intro left right lf rf ls rs lt rt le re pub lr rr
    obtain ⟨steps, trace⟩ := tracePublic reader le re pub lr rr
    exact ⟨steps, trace, outcomesPublic pub lr rr
      (completedCorrect reader le lr).2.1 (completedCorrect reader re rr).2.1⟩

end Snappy.GetUncompressedLength.RISCV64

theorem RISCV64.snappy_get_uncompressed_length.equal : SnappyProofs.Equal Snappy.GetUncompressedLength.RISCV64.contract :=
  Snappy.GetUncompressedLength.RISCV64.equalUsingReader RISCV64.snappy_read_length.equal
