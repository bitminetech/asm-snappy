import SnappyProofs.RISCV64Fetch

namespace SnappyProofs.RISCV64Scalar

open LeanRV64D LeanRV64D.Functions

abbrev Observation := Addr × instruction

/-- A concrete list of retired instruction observations. Each head is tied
both to the live PC and to the instruction produced by Sail fetch and decode. -/
def FetchedPath {Row : Type} (observe : Row → Observation) :
    RegisterMachine → List Row → RegisterMachine → Prop
  | state, [], final => state = final
  | state, row :: rest, final =>
    ∃ after, state.regs.get? .PC = some (observe row).1 ∧
      retireFetched.run state = .ok (some (observe row).2) after ∧ FetchedPath observe after rest final

/-- An arbitrary successful fetched run that stops at its first visit to the
caller continuation. The observation list is produced by actual Sail steps. -/
def CompletedPath (stop : Addr) : RegisterMachine → List Observation → RegisterMachine → Prop
  | state, [], final => state = final ∧ final.regs.get? .PC = some stop
  | state, row :: rest, final =>
    ∃ after, state.regs.get? .PC = some row.1 ∧ row.1 ≠ stop ∧
      retireFetched.run state = .ok (some row.2) after ∧ CompletedPath stop after rest final

theorem FetchedPath.to_completed {Row : Type} (observe : Row → Observation) {stop : Addr}
    {start final : RegisterMachine} {path : List Row}
    (run : FetchedPath observe start path final)
    (early : ∀ row ∈ path, (observe row).1 ≠ stop)
    (returns : final.regs.get? .PC = some stop) :
    CompletedPath stop start (path.map observe) final := by
  induction path generalizing start with
  | nil => exact ⟨run, returns⟩
  | cons row rest ih =>
    obtain ⟨after, pc, retired, tail⟩ := run
    exact ⟨after, pc, early row List.mem_cons_self, retired,
      ih tail (fun later member => early later (List.mem_cons_of_mem row member))⟩

/-- Every complete fetched run from a given state to the same continuation
has the same instruction observations and the same final machine. -/
theorem CompletedPath.deterministic {stop : Addr} {start left right : RegisterMachine}
    {leftPath rightPath : List Observation}
    (first : CompletedPath stop start leftPath left)
    (second : CompletedPath stop start rightPath right) : leftPath = rightPath ∧ left = right := by
  induction leftPath generalizing start rightPath with
  | nil =>
    obtain ⟨same, halted⟩ := first
    cases rightPath with
    | nil => exact ⟨rfl, same.symm.trans second.1⟩
    | cons row rest =>
      obtain ⟨_, pc, notTerminal, _, _⟩ := second
      rw [same, halted] at pc
      exact False.elim (notTerminal (Option.some.inj pc.symm))
  | cons lRow lRest ih =>
    obtain ⟨lNext, lPC, lNotTerminal, lRetired, lTail⟩ := first
    cases rightPath with
    | nil =>
      obtain ⟨same, halted⟩ := second
      rw [same, halted] at lPC
      exact False.elim (lNotTerminal (Option.some.inj lPC.symm))
    | cons rRow rRest =>
      obtain ⟨rNext, rPC, _, rRetired, rTail⟩ := second
      have samePC := Option.some.inj (lPC.symm.trans rPC)
      have sameStep := EStateM.Result.ok.inj (lRetired.symm.trans rRetired)
      have sameRow : lRow = rRow := Prod.ext samePC (Option.some.inj sameStep.1)
      rw [← sameStep.2] at rTail
      obtain ⟨sameRest, sameFinal⟩ := ih lTail rTail
      rw [sameRow, sameRest]
      exact ⟨rfl, sameFinal⟩

/-- Scalar retirement preserves the CSRs that establish a bare machine. -/
theorem BareMachine.after {m after : RegisterMachine} (bare : BareMachine m)
    (same : SystemRegistersAgree m after) : BareMachine after := by
  refine ⟨(same .cur_privilege (by unfold IsSystemRegister; decide +kernel)).trans bare.privilege, ?_⟩
  obtain ⟨value, lookup, status⟩ := bare.status
  exact ⟨value, (same .mstatus (by unfold IsSystemRegister; decide +kernel)).trans lookup, status⟩

end SnappyProofs.RISCV64Scalar
