import SnappyProofs.Compress.ARM64Expected
import SnappyProofs.Compress.ARM64ScopedExecution
import SnappyProofs.Compress.ARM64Public

namespace Snappy.Compress.ARM64

open Arm64

theorem Runs.checked {start finish : Invocation} {count : Nat} {trace : List Access}
    (entry : Entry start) (run : Runs start finish count trace) : Completes start finish.cpu count trace := by
  obtain ⟨model, steps, accesses, checked, _, _, _, _, _⟩ := executes_functionally entry
  have outsideA : ¬ CodePC start.cpu.pc finish.cpu.pc := run.2.2.1.symm ▸ entry.returnOutside
  have outsideB : ¬ CodePC start.cpu.pc model.pc := checked.2.2.symm ▸ entry.returnOutside
  obtain ⟨rfl, rfl, rfl⟩ := run.2.2.2.deterministic checked.1.native outsideA outsideB
  exact checked

private theorem conflict_free {start : Invocation} {event other : Access}
    (localGrant : Access.Within start event) (foreign : ConcurrentGrant start other) :
    ¬∃ address, event.covers address ∧ other.covers address ∧ (event.kind = .write ∨ other.kind = .write) := by
  rintro ⟨address, ⟨i, inside, rfl⟩, somebody, conflict⟩
  have here := localGrant i inside
  have otherGrant := foreign _ somebody
  rcases event with ⟨kind, p, width⟩
  cases kind
  · exact otherGrant.2 (conflict.resolve_left (by intro impossible; cases impossible)) (.inr here)
  · exact otherGrant.2 (conflict.resolve_left (by intro impossible; cases impossible)) (.inl here)
  · exact otherGrant.1 here

theorem equalProof : SnappyProofs.Equal expected := by
  constructor
  · intro start entry
    obtain ⟨finish, count, trace, run, _, _, _, _, _⟩ := executes_functionally entry
    exact ⟨{start with cpu := finish}, count, trace, rfl, run.2.1, run.2.2, run.1.native⟩
  · intro start finish count trace entry run
    have _placement : finish.place = start.place := run.1
    have actual := run.checked entry
    obtain ⟨bound, ref, raw, abi, effects⟩ := refines_functionally entry actual
    have grants :=  completed_scope entry actual
    have vectorState := congrArg State.vregs effects.platform
    refine ⟨bound, ref, ⟨grants, raw.cells, ?_⟩, ⟨abi, vectorState⟩, effects⟩
    intro event seen other grant
    exact conflict_free (grants.1 event seen) grant
  · intro left right afterLeft afterRight leftCount rightCount leftTrace rightTrace a b same l r
    obtain ⟨count, trace, _⟩ := public_completes a b same (l.checked a) (r.checked b)
    exact ⟨count, trace⟩
  · intro left right afterLeft afterRight leftCount rightCount leftTrace rightTrace a b same l r
    obtain ⟨count, trace, result⟩ := public_completes a b same (l.checked a) (r.checked b)
    refine ⟨count, trace, ?_⟩
    change SameOutcome afterLeft afterRight afterLeft.cpu afterRight.cpu
    unfold SameOutcome outputBody at result ⊢
    rw [l.1, r.1]
    exact result

end Snappy.Compress.ARM64

theorem ARM64.snappy_compress.equal : SnappyProofs.Equal Snappy.Compress.ARM64.expected :=
  Snappy.Compress.ARM64.equalProof
