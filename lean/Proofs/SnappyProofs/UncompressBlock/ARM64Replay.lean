import SnappyProofs.UncompressBlock.ARM64Prelude

namespace Snappy.UncompressBlock.ARM64

open Arm64

def AtLocalInstruction (base : Address) (state : State) (instruction : Instr) : Prop :=
  ∃ index < 95, state.pc = base + BitVec.ofNat 64 (4 * index) ∧ decoded index = some instruction

/-- The exact counted path of real memory-fetched instructions and architectural
accesses. Each constructor uses the pinned evaluator and begins in a running
state. -/
inductive TracedSteps (base : Address) : Nat → List Access → State → State → Prop where
  | done (state : State) : TracedSteps base 0 [] state state
  | step {first final : State} {instruction : Instr} {steps : Nat} {trace : List Access}
      (site : AtLocalInstruction base first instruction)
      (running : first.status = .Running)
      (fetch : (program base).fetchMem first.mem first.pc = some instruction)
      (rest : TracedSteps base steps trace ((program base).evalInst instruction first) final) :
      TracedSteps base (steps + 1) (instructionAccess first instruction ++ trace) first final

theorem TracedSteps.toSteps {base : Address} {steps : Nat} {trace : List Access} {first final : State}
    (execution : TracedSteps base steps trace first final) : Steps (program base) first final := by
  induction execution with
  | done state => exact .refl state
  | step _ running fetch _ ih => exact .step (.exec running fetch) ih

theorem TracedSteps.append {base : Address} {leftSteps rightSteps : Nat}
    {leftTrace rightTrace : List Access} {first middle final : State}
    (left : TracedSteps base leftSteps leftTrace first middle)
    (right : TracedSteps base rightSteps rightTrace middle final) :
    TracedSteps base (leftSteps + rightSteps) (leftTrace ++ rightTrace) first final := by
  induction left with
  | done => simpa using right
  | @step state _ instruction steps trace site running fetch rest ih =>
    rw [List.append_assoc, Nat.add_right_comm steps 1 rightSteps]
    exact .step site running fetch (ih right)

theorem TracedSteps.deterministic {base : Address} {steps : Nat} {leftTrace rightTrace : List Access}
    {first leftFinal rightFinal : State}
    (left : TracedSteps base steps leftTrace first leftFinal)
    (right : TracedSteps base steps rightTrace first rightFinal) :
    leftFinal = rightFinal ∧ leftTrace = rightTrace := by
  induction left generalizing rightFinal rightTrace with
  | done =>
    cases right
    exact ⟨rfl, rfl⟩
  | @step state final instruction steps trace leftSite leftRun leftFetch next ih =>
    cases right with
    | @step _ _ other _ otherTrace rightSite rightRun rightFetch otherNext =>
      have eq := Option.some.inj (leftFetch.symm.trans rightFetch)
      subst other
      obtain ⟨finalEq, traceEq⟩ := ih otherNext
      exact ⟨finalEq, congrArg (instructionAccess state instruction ++ ·) traceEq⟩


theorem TracedSteps.single {base : Address} {state : State} {index : Nat} {instruction : Instr}
    (inside : index < 95) (decodedAt : decoded index = some instruction)
    (running : state.status = .Running) (loaded : ImageLoaded base state.mem)
    (pc : state.pc = base + BitVec.ofNat 64 (4 * index)) :
    TracedSteps base 1 (instructionAccess state instruction) state
      ((program base).evalInst instruction state) := by
  have fetched : (program base).fetchMem state.mem state.pc = some instruction := by
    rw [pc]
    exact (fetch_word loaded inside).trans decodedAt
  simpa only [List.append_nil] using
    (TracedSteps.step ⟨index, inside, pc, decodedAt⟩ running fetched (TracedSteps.done ((program base).evalInst instruction state)))

theorem replay_prelude_prefix {initial : State} (entry : CallEntry initial) (index : Nat)
    (inside : index ≤ 5) :
    ∃ trace, TracedSteps initial.pc index trace initial (preludePrefix initial index) := by
  induction index with
  | zero =>
    exact ⟨[], .done initial⟩
  | succ index ih =>
    have smaller : index < 5 := by omega
    obtain ⟨trace, path⟩ := ih (by omega)
    have current := prelude_prefix_state entry index (by omega)
    dsimp only at current
    obtain ⟨pc, running, memory⟩ := current
    have liveBytes : ImageLoaded initial.pc (preludePrefix initial index).mem := by
      rw [memory]
      exact entry.image
    have fetch : (program initial.pc).fetchMem (preludePrefix initial index).mem
        (preludePrefix initial index).pc = some prelude[index]! := by
      rw [pc, fetch_word liveBytes (by change index < 95; omega)]
      exact prelude_decodes ⟨index, smaller⟩
    have next : TracedSteps initial.pc 1 (instructionAccess (preludePrefix initial index) prelude[index]!)
        (preludePrefix initial index) (preludePrefix initial (index + 1)) := by
      rw [prelude_prefix_next initial index smaller]
      simpa using (TracedSteps.step ⟨index, by omega, pc, prelude_decodes ⟨index, smaller⟩⟩ running fetch (.done _))
    exact ⟨_, path.append next⟩

theorem replay_prelude {initial : State} (entry : CallEntry initial) :
    ∃ trace, TracedSteps initial.pc 5 trace initial (evalPrelude initial) :=
  replay_prelude_prefix entry 5 (by decide)


def evaluatePrefix (base : Address) (instructions : List Instr) (state : State) (count : Nat) : State :=
  (instructions.take count).foldl (fun current instruction => (program base).evalInst instruction current) state

theorem replay_fixed_prefix {base : Address} {startIndex : Nat} {instructions : List Instr}
    {initial : State} (count : Nat) (inside : count ≤ instructions.length)
    (decodeAt : ∀ index < instructions.length, decoded (startIndex + index) = some instructions[index]!)
    (imageExtent : startIndex + instructions.length ≤ 95)
    (atInstruction : ∀ index < count,
      let current := evaluatePrefix base instructions initial index
      current.status = .Running ∧ ImageLoaded base current.mem ∧
        current.pc = base + BitVec.ofNat 64 (4 * (startIndex + index))) :
    ∃ trace, TracedSteps base count trace initial (evaluatePrefix base instructions initial count) := by
  induction count with
  | zero => exact ⟨[], .done initial⟩
  | succ count ih =>
    have inBody : count < instructions.length := by omega
    obtain ⟨trace, path⟩ := ih (by omega) (fun index smaller => atInstruction index (by omega))
    obtain ⟨running, loaded, pc⟩ := atInstruction count (by omega)
    have stepped := TracedSteps.single (by omega : startIndex + count < 95)
      (decodeAt count inBody) running loaded pc
    have next : evaluatePrefix base instructions initial (count + 1) =
        (program base).evalInst instructions[count]! (evaluatePrefix base instructions initial count) := by
      unfold evaluatePrefix
      rw [List.take_succ_eq_append_getElem inBody, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, getElem!_pos instructions count inBody]
    rw [← next] at stepped
    exact ⟨trace ++ _, path.append stepped⟩

end Snappy.UncompressBlock.ARM64
