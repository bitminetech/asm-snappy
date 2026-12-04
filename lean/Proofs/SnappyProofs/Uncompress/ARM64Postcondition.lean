import SnappyProofs.Uncompress.ARM64Execution

namespace Snappy.Uncompress.ARM64

open Arm64

theorem terminates (verified : CalleeProofs) (s : Invocation) (entry : Entry s) :
    ∃ finish steps trace, Runs s finish steps trace := by
  obtain ⟨final, count, trace, ⟨actual, running, abi, _, _, _, _⟩, _, _⟩ := complete_execution verified entry
  exact ⟨{s with cpu := final}, count, trace, rfl, running, abi.pc, actual⟩

theorem completed_unique {s a b : Invocation} (entry : Entry s)
    (left : Runs s a i x) (right : Runs s b j y) :
    a = b ∧ i = j ∧ x = y := by
  have outsideA : ¬ CodePC s a.cpu.pc := left.2.2.1.symm ▸ return_external entry
  have outsideB : ¬ CodePC s b.cpu.pc := right.2.2.1.symm ▸ return_external entry
  obtain ⟨states, count, trace⟩ := left.2.2.2.deterministic right.2.2.2 outsideA outsideB
  have metadata := congrArg (fun cpu => {s with cpu := cpu}) states
  exact ⟨left.1.trans (metadata.trans right.1.symm), count, trace⟩

theorem completed_trace (verified : CalleeProofs) {s finish : Invocation} {steps : Nat} {trace : List Access}
    (entry : Entry s) (run : Runs s finish steps trace) :
    TraceDescription s steps trace := by
  obtain ⟨final, count, observed, ⟨actual, running, kept, _, _, _, shape⟩, _, _⟩ :=
    complete_execution verified entry
  let canonical := {s with cpu := final}
  have execution : Runs s canonical count observed := ⟨rfl, running, kept.pc, actual⟩
  obtain ⟨_, stepsEq, traceEq⟩ := completed_unique entry execution run
  rwa [stepsEq, traceEq] at shape

theorem completed_correct (verified : CalleeProofs) {s finish : Invocation} {steps : Nat} {trace : List Access}
    (entry : Entry s) (run : Runs s finish steps trace) :
    steps ≤ expected.bound s ∧ ReferenceAt s finish.cpu ∧
      Footprint s finish trace ∧ ABI s finish ∧ PlatformEffects s finish := by
  obtain ⟨final, count, observed, ⟨actual, running, kept, bound, env, owned, _⟩, reference, framed⟩ :=
    complete_execution verified entry
  let canonical := {s with cpu := final}
  have execution : Runs s canonical count observed := ⟨rfl, running, kept.pc, actual⟩
  obtain ⟨state, stepsEq, traceEq⟩ := completed_unique entry execution run
  have machine : final = finish.cpu := by
    have eq := congrArg Invocation.cpu state
    exact eq
  subst final
  subst count
  subst observed
  have platform := env.platform
  have vregs : finish.cpu.vregs = s.cpu.vregs := by
    have equal := congrArg State.vregs platform
    exact equal
  have filesystem : finish.cpu.fs = s.cpu.fs := by
    have equal := congrArg State.fs platform
    exact equal
  have systemTrace : finish.cpu.trace = s.cpu.trace := by
    have equal := congrArg State.trace platform
    exact equal
  have oracle : finish.cpu.oracleIdx = s.cpu.oracleIdx := by
    have equal := congrArg State.oracleIdx platform
    exact equal
  refine ⟨bound, reference, ⟨?_, framed⟩, ⟨kept, vregs⟩, ⟨env.permission, filesystem, systemTrace, oracle⟩⟩
  intro before access tail divided
  rw [divided] at owned
  have granted := owned.access
  exact ⟨granted, granted.foreign_disjoint entry⟩

end Snappy.Uncompress.ARM64
