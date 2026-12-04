import SnappyProofs.CompressBlock.ARM64Counted

namespace Snappy.CompressBlock.ARM64

open Arm64

/-- A measured prefix with the exact instruction observations retained
in execution order. -/
inductive RecordedPath (base : Addr) : State → State → Nat → List Access → Prop where
  | refl (s : State) : RecordedPath base s s 0 []
  | step {s m t : State} {op : Instr} {n : Nat} {log : List Access}
      (first : Retirement base op s m) (rest : RecordedPath base m t n log) :
      RecordedPath base s t (n + 1) (observation s m op ++ log)

theorem CountedSteps.entryRunning {base : Addr} {s t : State} {n : Nat}
    (path : CountedSteps base s t n) (live : t.status = .Running) : s.status = .Running := by
  cases path with
  | refl => exact live
  | step first _ =>
    cases first with
    | exec _ running _ _ _ => exact running

theorem FetchedStep.record {base : Addr} {s t : State}
    (step : FetchedStep base s t) (live : t.status = .Running) :
    ∃ op, Nonempty (Retirement base op s t) := by
  cases step with
  | @exec site operation image running pc opcode evaluated =>
    exact ⟨operation, ⟨⟨site, pc, opcode, image, running, live, evaluated⟩⟩⟩

theorem CountedSteps.record {base : Addr} {s t : State} {n : Nat}
    (path : CountedSteps base s t n) (live : t.status = .Running) :
    ∃ log, RecordedPath base s t n log := by
  induction path with
  | refl => exact ⟨[], .refl _⟩
  | step first rest ih =>
    obtain ⟨op, ⟨retired⟩⟩ := first.record (CountedSteps.entryRunning rest live)
    obtain ⟨log, measured⟩ := ih live
    exact ⟨_, .step retired measured⟩

/-- A recorded path before the leaf's actual return contributes all
of its accesses and no instruction after that return. -/
theorem RecordedPath.prepend {base : Addr} {s m t : State}
    {n k : Nat} {prefixLog tailLog : List Access}
    (path : RecordedPath base s m n prefixLog) (outside : ReturnOutside base s)
    (tail : Invocation base m t k tailLog) :
    Invocation base s t (n + k) (prefixLog ++ tailLog) := by
  induction path with
  | refl => simpa only [Nat.zero_add, List.nil_append] using tail
  | @step before middle _ op n log first _ ih =>
    have link : middle.readReg64 .lr = before.readReg64 .lr := first.abi.link
    have outside' : ReturnOutside base middle := by
      intro i
      rw [link]
      exact outside i
    have suffix := ih outside' tail
    obtain ⟨_, site, atSite⟩ := suffix.entry
    have noReturn : ∀ r, op ≠ .ret r := by
      intro r returned
      subst op
      have lr := site_return_register first.opcode
      subst r
      have pc : middle.pc = before.readReg64 .lr := by rw [← first.evaluated]; rfl
      exact outside site (pc.symm.trans atSite)
    rw [show (n + 1) + k = (n + k) + 1 by omega, List.append_assoc]
    exact .executed first noReturn suffix

theorem CountedSteps.split_two {base : Addr} {s t : State}
    (path : CountedSteps base s t 2) : ∃ m, FetchedStep base s m ∧ FetchedStep base m t := by
  cases path with
  | step first rest =>
    cases rest with
    | step second finish =>
      cases finish with
      | refl => exact ⟨_, first, second⟩

end Snappy.CompressBlock.ARM64
