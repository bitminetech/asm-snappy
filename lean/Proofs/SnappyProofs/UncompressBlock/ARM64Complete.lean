import SnappyProofs.UncompressBlock.ARM64Abi
import SnappyProofs.UncompressBlock.ARM64Decode

namespace Snappy.UncompressBlock.ARM64

open Arm64

def CompletedRun (initial final : State) (steps : Nat) (trace : List Access) : Prop :=
  TracedSteps initial.pc steps trace initial final ∧ final.pc = initial.readReg64 (.gpr 30)

private theorem instruction_inside {initial state : State} {instruction : Instr}
    (site : AtLocalInstruction initial.pc state instruction) : CodeByte initial state.pc := by
  obtain ⟨index, inside, pc, _⟩ := site
  exact ⟨4 * index, by change 4 * index < 4 * 95; omega, pc⟩

/-- Two return-terminated local runs from one machine state have the same
final state, retired instruction count, and architectural access trace. -/
theorem TracedSteps.completedUnique {initial start left right : State}
    {leftSteps rightSteps : Nat} {leftTrace rightTrace : List Access}
    (ranLeft : TracedSteps initial.pc leftSteps leftTrace start left)
    (ranRight : TracedSteps initial.pc rightSteps rightTrace start right)
    (leftOut : ¬ CodeByte initial left.pc) (rightOut : ¬ CodeByte initial right.pc) :
    left = right ∧ leftSteps = rightSteps ∧ leftTrace = rightTrace := by
  induction ranLeft generalizing right rightSteps rightTrace with
  | done =>
    cases ranRight with
    | done => exact ⟨rfl, rfl, rfl⟩
    | step site _ _ _ => exact (leftOut (instruction_inside site)).elim
  | @step state final instruction steps trace site _ leftFetch rest ih =>
    cases ranRight with
    | done => exact (rightOut (instruction_inside site)).elim
    | @step _ _ other rightCount otherTrace _ _ rightFetch otherRest =>
      have same := Option.some.inj (leftFetch.symm.trans rightFetch)
      subst other
      obtain ⟨finish, count, accesses⟩ := ih otherRest leftOut rightOut
      exact ⟨finish, congrArg (· + 1) count, congrArg (instructionAccess state instruction ++ ·) accesses⟩

theorem TracedSteps.fetchWithin {initial start final : State} {steps : Nat} {trace : List Access}
    (execution : TracedSteps initial.pc steps trace start final) :
    ∀ access ∈ trace, access.kind = .fetch → ∀ address, Region access.base access.bytes address →
      CodeByte initial address := by
  induction execution with
  | done => simp
  | @step state _ instruction _ _ site _ _ _ ih =>
    intro access occurrence kind address valid
    rw [List.mem_append] at occurrence
    rcases occurrence with occurrence | later
    · obtain ⟨index, inside, pc, _⟩ := site
      change access ∈ ⟨.fetch, state.pc, 4⟩ :: _ at occurrence
      rw [List.mem_cons] at occurrence
      rcases occurrence with rfl | data
      · obtain ⟨lane, within, addressEq⟩ := valid
        change lane < 4 at within
        refine ⟨4 * index + lane, by change 4 * index + lane < 4 * 95; omega, ?_⟩
        rw [addressEq, pc, BitVec.ofNat_add, BitVec.add_assoc]
      · cases instruction <;> simp only [List.not_mem_nil, List.mem_cons, or_false] at data
        case ldr => subst access; cases kind
        case str => subst access; cases kind
        case ldp => rcases data with rfl | rfl <;> cases kind
    · exact ih access later kind address valid

/-- A complete model call returns through the original link and preserves
the platform state and register contract. -/
theorem complete_execution {initial : State} (entry : CallEntry initial) :
    ∃ final steps trace, CompletedRun initial final steps trace ∧
      steps ≤ (6 * outputSize initial + 500) * sourceSize initial + 11 ∧
      returnedReference initial final ∧ PreservesAbi initial final := by
  obtain ⟨final, steps, trace, ran, bound, post⟩ := replay_decode_call entry
  have abi := ran.preservesAbi
  exact ⟨final, steps, trace, ⟨ran, post.1.trans abi.link⟩, bound, post, abi⟩

theorem completed_correct {initial final : State} {steps : Nat} {trace : List Access}
    (entry : CallEntry initial) (ran : CompletedRun initial final steps trace) :
    steps ≤ (6 * outputSize initial + 500) * sourceSize initial + 11 ∧
      returnedReference initial final ∧ PreservesAbi initial final := by
  obtain ⟨expected, expectedSteps, expectedTrace, predicted, bound, post, abi⟩ := complete_execution entry
  have outside {state : State} (returned : state.pc = initial.readReg64 (.gpr 30)) :
      ¬ CodeByte initial state.pc := by rw [returned]; exact entry.linkOutside
  obtain ⟨finish, count, accesses⟩ :=
    ran.1.completedUnique predicted.1 (outside ran.2) (outside predicted.2)
  rw [finish, count]
  exact ⟨bound, post, abi⟩

end Snappy.UncompressBlock.ARM64
