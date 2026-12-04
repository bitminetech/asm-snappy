import SnappyProofs.ReadLength.RISCV64ContractSafety
import SnappyProofs.ReadLength.RISCV64Outcome

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar

private theorem canonical {s : CallState} (entry : callEntry s) :
    ∃ t, callRuns s t (invocationTrace s).length (invocationTrace s) ∧
      callReference s t ∧ callFootprint s t (invocationTrace s) ∧ callABI s t ∧ callEffects s t := by
  obtain ⟨e, grants, policy, _⟩ := entry
  obtain ⟨m, v, ran, regs, pc, preserved, effects, footprint, result⟩ := invocationFetched s e grants policy
  let t := withMachine s m
  have finalPC : t.machine.regs.get? .PC = some (s.view.reg 1#5) := by rw [show t.machine = m from rfl, regs.pc, pc]
  refine ⟨t, ⟨rfl, rfl, finalPC, ran⟩, ?_, ⟨invocationTrace_safe e, footprint⟩, ⟨finalPC, ?_⟩,
    ⟨effects, traceNonconflict e⟩⟩
  · unfold callReference decodedReference at *
    cases answer : SnappyReference.readLength s.call.bytes with
    | none =>
      simp only [answer] at result ⊢
      exact ⟨(regs.gprs 10#5).trans (congrArg some result.1), result.2⟩
    | some pair =>
      obtain ⟨n, used⟩ := pair
      simp only [answer] at result ⊢
      exact ⟨(regs.gprs 10#5).trans (congrArg some result.1), result.2⟩
  · intro r saved
    exact (regs.gprs r).trans (congrArg some (preserved r saved))

private theorem runsExpected {s t expected : CallState} {n : Nat} {trace : List Event}
    (entry : Entry s) (actual : callRuns s t n trace)
    (proved : callRuns s expected (invocationTrace s).length (invocationTrace s)) :
    t = expected ∧ trace = invocationTrace s ∧ n = (invocationTrace s).length := by
  obtain ⟨tLinked, count, tEnd, actualRun⟩ := actual
  obtain ⟨expectedLinked, _, expectedEnd, expectedRun⟩ := proved
  obtain ⟨sameMachine, events⟩ := actualRun.unique expectedRun tEnd expectedEnd (callerOutside entry)
  exact ⟨tLinked.trans ((congrArg (withMachine s) sameMachine).trans expectedLinked.symm),
    events, count.symm.trans (congrArg List.length events)⟩

private theorem correct {s t : CallState} {n : Nat} {trace : List Event}
    (entry : callEntry s) (actual : callRuns s t n trace) :
    trace = invocationTrace s ∧ n = (invocationTrace s).length ∧
      callReference s t ∧ callFootprint s t trace ∧ callABI s t ∧ callEffects s t := by
  obtain ⟨expected, ran, result, frame, abi, effects⟩ := canonical entry
  obtain ⟨state, events, count⟩ := runsExpected entry.1 actual ran
  exact ⟨events, count, state.symm ▸ result, events.symm ▸ state.symm ▸ frame,
    state.symm ▸ abi, state.symm ▸ effects⟩

private theorem tracesPublic {a b : CallState} (pub : publicEq a b) : invocationTrace a = invocationTrace b := by
  obtain ⟨code, descriptor, input, output, _, prefixBytes, _⟩ := pub
  unfold invocationTrace
  rw [code, descriptor, input, output]
  exact expectedTrace_public prefixBytes

private theorem outcomesAgree {a b af bf : CallState} {n m : Nat} {left right : List Event}
    (ae : callEntry a) (be : callEntry b) (publicView : publicEq a b)
    (ar : callRuns a af n left) (br : callRuns b bf m right) :
    sameOutcome af bf := by
  have leftRef := (correct ae ar).2.2.1
  have rightRef := (correct be br).2.2.1
  obtain ⟨_, _, _, out, _, bytes, link⟩ := publicView
  have outBase := congrArg Region.base out
  obtain ⟨status, words⟩ := outputObservations ae.1 be.1 outBase bytes leftRef rightRef
  have returnEQ := ar.2.2.1.trans ((congrArg some link).trans br.2.2.1.symm)
  have aProvider := congrArg CallState.call ar.1
  have aPlace : af.call = a.call := aProvider
  have bProvider := congrArg CallState.call br.1
  have bPlace : bf.call = b.call := bProvider
  exact ⟨status, returnEQ, by rwa [aPlace, bPlace]⟩

theorem proveEqual : SnappyProofs.Equal contract := by
  constructor
  · intro s entry
    obtain ⟨t, ran, _⟩ := canonical entry
    exact ⟨t, (invocationTrace s).length, invocationTrace s, ran⟩
  · intro s t n trace entry actual
    obtain ⟨_, count, result, footprint, abi, effects⟩ := correct entry actual
    exact ⟨count.symm ▸ invocationTrace_bound s, result, footprint, abi, effects⟩
  · intro a b af bf n m left right ae be publicView ar br
    obtain ⟨aTrace, aSteps, _⟩ := correct ae ar
    obtain ⟨bTrace, bSteps, _⟩ := correct be br
    have same := tracesPublic publicView
    exact ⟨aSteps.trans ((congrArg List.length same).trans bSteps.symm),
      aTrace.trans (same.trans bTrace.symm)⟩
  · intro a b af bf n m left right ae be protectedView ar br
    obtain ⟨aTrace, aSteps, _⟩ := correct ae ar
    obtain ⟨bTrace, bSteps, _⟩ := correct be br
    have same := tracesPublic protectedView
    exact ⟨aSteps.trans ((congrArg List.length same).trans bSteps.symm),
      aTrace.trans (same.trans bTrace.symm), outcomesAgree ae be protectedView ar br⟩

end Snappy.ReadLength.RISCV64

theorem RISCV64.snappy_read_length.equal : SnappyProofs.Equal Snappy.ReadLength.RISCV64.contract :=
  Snappy.ReadLength.RISCV64.proveEqual
