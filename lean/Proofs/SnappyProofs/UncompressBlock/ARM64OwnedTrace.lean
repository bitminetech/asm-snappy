import SnappyProofs.UncompressBlock.ARM64StepMemory
import SnappyProofs.UncompressBlock.ARM64RestrictedEntry

namespace Snappy.UncompressBlock.ARM64

open Arm64

/-- The callee can read either input or an output byte written earlier in this
invocation. The caller's old output cannot authorize a read. -/
def GrantedAfter (initial : State) (prior : List Access) (access : Access) : Prop :=
  ∀ address, Region access.base access.bytes address →
    match access.kind with
    | .fetch => CodeByte initial address
    | .read => InputByte initial address ∨ (OutputByte initial address ∧ StoresAt prior address)
    | .write => OutputByte initial address

inductive OwnedTrace (initial : State) : List Access → List Access → Prop where
  | done (prior : List Access) : OwnedTrace initial prior []
  | next {prior tail : List Access} {access : Access}
      (grant : GrantedAfter initial prior access)
      (rest : OwnedTrace initial (prior ++ [access]) tail) : OwnedTrace initial prior (access :: tail)

private theorem store_prior {prior next : List Access} {address : Address}
    (written : StoresAt prior address) : StoresAt (prior ++ next) address := by
  obtain ⟨access, used, covers⟩ := written
  exact ⟨access, List.mem_append_left _ used, covers⟩

private theorem grants_extend {initial : State} {prior next : List Access} {access : Access}
    (granted : GrantedAfter initial prior access) : GrantedAfter initial (prior ++ next) access := by
  intro address lanes
  have observed := granted address lanes
  cases access with
  | mk kind base size =>
    cases kind
    · exact observed
    · rcases observed with input | ⟨output, written⟩
      · exact .inl input
      · exact .inr ⟨output, store_prior written⟩
    · exact observed

private theorem owns_prefix {initial : State} {prior head tail : List Access}
    (first : ∀ access ∈ head, GrantedAfter initial prior access)
    (rest : OwnedTrace initial (prior ++ head) tail) :
    OwnedTrace initial prior (head ++ tail) := by
  induction head generalizing prior with
  | nil => simpa using rest
  | cons access head ih =>
    have prefixed := List.append_assoc prior [access] head
    simp only [List.singleton_append] at prefixed
    refine .next (first access (by simp)) ?_
    exact ih (fun other inside => grants_extend (first other (by simp [inside])))
      (prefixed.symm ▸ rest)

private theorem checked_access_grant {initial current : State} {instruction : Instr}
    {prior : List Access}
    (site : AtLocalInstruction initial.pc current instruction)
    (running : current.status = .Running)
    (fetched : (program initial.pc).fetchMem current.mem current.pc = some instruction)
    (permissions : PermissionsUnchanged (restrictedState initial) current)
    (unwritten : ∀ address, ¬ StoresAt prior address → current.mem.cells address =
      (restrictedMemory initial).cells address)
    {access : Access} (event : access ∈ instructionAccess current instruction)
    (allowed : Authorized current access) : GrantedAfter initial prior access := by
  intro address region
  cases access with
  | mk kind base size =>
    cases kind with
    | fetch =>
      have step : TracedSteps initial.pc 1 (instructionAccess current instruction) current
          ((program initial.pc).evalInst instruction current) := by
        simpa only [List.append_nil] using TracedSteps.step site running fetched (.done _)
      exact step.fetchWithin _ event rfl address region
    | read =>
      change current.mem.canRead base size = true at allowed
      simp only [Memory.canRead, Bool.and_eq_true, perm_bytes, noLazy_bytes] at allowed
      obtain ⟨lane, valid, rfl⟩ := region
      have permission := allowed.1 lane valid
      rw [permissions] at permission
      rcases (restricted_read initial _).mp permission with input | output
      · exact .inl input
      · refine .inr ⟨output, ?_⟩
        classical
        by_cases stored : StoresAt prior (base + BitVec.ofNat 64 lane)
        · exact stored
        · exfalso
          have initialized := allowed.2 lane valid
          have same := unwritten _ stored
          have lazy := (restricted_uninitialized initial _).mpr output
          have equality : current.mem.isLazyFree (base + BitVec.ofNat 64 lane) =
              (restrictedMemory initial).isLazyFree (base + BitVec.ofNat 64 lane) := by
            unfold Memory.isLazyFree
            rw [same]
          rw [equality, lazy] at initialized
          cases initialized
    | write =>
      change current.mem.canWrite base size = true at allowed
      simp only [Memory.canWrite, perm_bytes, Bool.and_eq_true] at allowed
      obtain ⟨lane, valid, rfl⟩ := region
      have writable := (allowed lane valid).1
      rw [permissions] at writable
      exact (restricted_write initial _).mp writable

theorem CheckedTrace.ownedFrom {initial start final : State} {steps : Nat} {trace prior : List Access}
    (execution : CheckedTrace initial.pc steps trace start final)
    (permissions : PermissionsUnchanged (restrictedState initial) start)
    (unwritten : ∀ address, ¬ StoresAt prior address → start.mem.cells address =
      (restrictedMemory initial).cells address) : OwnedTrace initial prior trace := by
  induction execution generalizing prior with
  | done => exact .done _
  | @step current _ _ _ instruction site running fetched allowed rest ih =>
    have memory := step_memory initial.pc current instruction site.permitted
    apply owns_prefix
    · intro access event
      exact checked_access_grant site running fetched permissions unwritten event (allowed access event)
    · apply ih
      · intro address
        exact (memory.permissions address).trans (permissions address)
      · intro address outside
        have noEarlier : ¬ StoresAt prior address := fun h => outside (store_prior h)
        have noCurrent : ¬ StoresAt (instructionAccess current instruction) address := by
          rintro ⟨access, event, covered⟩
          exact outside ⟨access, List.mem_append_right _ event, covered⟩
        exact (memory.outside address noCurrent).trans (unwritten address noEarlier)

/-- The real completed invocation has a chronological architectural trace
confined to its exact code and borrowed Span allocations. -/
theorem completed_owned_trace {initial final : State} {steps : Nat} {trace : List Access}
    (entry : CallEntry initial) (run : CompletedRun initial final steps trace) :
    OwnedTrace initial [] trace := by
  obtain ⟨shadow, shadowSteps, shadowTrace, shadowRun, _, result, _⟩ :=
    complete_execution (restricted_entry entry)
  have checked : CheckedTrace initial.pc shadowSteps shadowTrace (restrictedState initial) shadow :=
    shadowRun.1.checked result.2.1
  have owned := checked.ownedFrom (prior := []) (fun _ => rfl) (fun _ _ => rfl)
  obtain ⟨lifted, liftedRun, relation⟩ := checked.lift (restricted_refines entry) result.2.1
  have returned : lifted.pc = initial.readReg64 (.gpr 30) := by
    have pc := congrArg State.pc relation.core
    exact pc.symm.trans shadowRun.2
  have leftOut : ¬ CodeByte initial final.pc := by rw [run.2]; exact entry.linkOutside
  have rightOut : ¬ CodeByte initial lifted.pc := by rw [returned]; exact entry.linkOutside
  obtain ⟨_, _, sameTrace⟩ := run.1.completedUnique liftedRun leftOut rightOut
  exact sameTrace.symm ▸ owned

private theorem grant_in_call {initial : State} {prior : List Access} {access : Access}
    (owned : GrantedAfter initial prior access) : WithinGrant initial (outputSize initial) access := by
  intro address region
  have permitted := owned address region
  cases access with
  | mk kind base size =>
    cases kind
    · exact permitted
    · rcases permitted with input | output
      · exact input.elim Or.inl (fun input => .inr (input.elim Or.inl (fun source => .inr (.inl source))))
      · exact .inr (.inr (.inr output.1))
    · exact permitted

theorem OwnedTrace.withinCall {initial : State} {prior trace : List Access}
    (owned : OwnedTrace initial prior trace) {access : Access} (member : access ∈ trace) :
    WithinGrant initial (outputSize initial) access := by
  induction owned with
  | done => cases member
  | next grant rest ih =>
    rw [List.mem_cons] at member
    rcases member with rfl | after
    · exact grant_in_call grant
    · exact ih after

/-- Independently granted concurrent accesses cannot race an event in the
decoder's real trace. -/
theorem completed_conflict_free {initial final : State} {steps : Nat} {trace : List Access}
    {access other : Access} (entry : CallEntry initial) (run : CompletedRun initial final steps trace)
    (occurs : access ∈ trace) (otherOwns : PermittedConcurrentAccess initial other) :
    ¬ Conflicts access other :=
  grants_conflict_free (Nat.le_refl _) ((completed_owned_trace entry run).withinCall occurs) otherOwns

end Snappy.UncompressBlock.ARM64
