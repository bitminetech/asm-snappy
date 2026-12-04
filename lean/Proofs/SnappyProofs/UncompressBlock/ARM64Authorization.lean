import SnappyProofs.UncompressBlock.ARM64Replay

namespace Snappy.UncompressBlock.ARM64

open Arm64

def Authorized (state : State) (access : Access) : Prop :=
  match access.kind with
  | .fetch => state.mem.canExec access.base access.bytes = true
  | .read => state.mem.canRead access.base access.bytes = true
  | .write => state.mem.canWrite access.base access.bytes = true

theorem fetched_executable {base : Address} {state : State} {instruction : Instr}
    (fetch : (program base).fetchMem state.mem state.pc = some instruction) :
    state.mem.canExec state.pc 4 = true := by
  by_cases executable : state.mem.canExec state.pc 4 = true
  · exact executable
  · have disabled : state.mem.canExec state.pc 4 = false := Bool.eq_false_iff.mpr executable
    have hooks : (program base).externAt? state.pc = none := rfl
    by_cases aligned : state.pc.toNat % 4 = 0 <;>
      simp [Program.fetchMem, hooks, aligned, disabled] at fetch

theorem surviving_load {base : Address} {state : State} (width : Width) (size : MemWidth)
    (signed : Bool) (dst : Reg) (address : AddrMode)
    (running : ((program base).evalInst (.ldr width size signed dst address) state).status = .Running) :
    state.mem.canRead (evalAddrMode state address).1 size.bytes = true := by
  by_cases readable : state.mem.canRead (evalAddrMode state address).1 size.bytes = true
  · exact readable
  · have disabled : state.mem.canRead (evalAddrMode state address).1 size.bytes = false :=
      Bool.eq_false_iff.mpr readable
    cases alignment : checkAddrSPAligned state address <;>
      simp [Program.evalInst, execInstWithSvc, alignment, disabled, State.setStatus] at running

theorem surviving_store {base : Address} {state : State} (size : MemWidth)
    (src : Reg) (address : AddrMode)
    (running : ((program base).evalInst (.str size src address) state).status = .Running) :
    state.mem.canWrite (evalAddrMode state address).1 size.bytes = true := by
  by_cases writable : state.mem.canWrite (evalAddrMode state address).1 size.bytes = true
  · exact writable
  · have disabled : state.mem.canWrite (evalAddrMode state address).1 size.bytes = false :=
      Bool.eq_false_iff.mpr writable
    cases alignment : checkAddrSPAligned state address <;>
      simp [Program.evalInst, execInstWithSvc, alignment, disabled, State.setStatus] at running

theorem surviving_pair {base : Address} {state : State} (width : Width)
    (signed : Bool) (first second : Reg) (address : AddrMode)
    (running : ((program base).evalInst (.ldp width signed first second address) state).status = .Running) :
    let ea := (evalAddrMode state address).1
    let count := if signed || width == .W32 then 4 else 8
    state.mem.canRead ea count = true ∧
      state.mem.canRead (ea + BitVec.ofNat 64 count) count = true := by
  cases signed <;> cases width
  all_goals
    first
    | (change state.mem.canRead (evalAddrMode state address).1 4 = true ∧
          state.mem.canRead ((evalAddrMode state address).1 + 4#64) 4 = true
       by_cases both : (state.mem.canRead (evalAddrMode state address).1 4 &&
         state.mem.canRead ((evalAddrMode state address).1 + 4#64) 4) = true
       · simpa only [Bool.and_eq_true] using both
       · have denied := Bool.eq_false_iff.mpr both
         cases alignment : checkAddrSPAligned state address <;>
           simp [Program.evalInst, execInstWithSvc, alignment, MemWidth.bytes, denied,
             State.setStatus] at running
       done)
    | (change state.mem.canRead (evalAddrMode state address).1 8 = true ∧
          state.mem.canRead ((evalAddrMode state address).1 + 8#64) 8 = true
       by_cases both : (state.mem.canRead (evalAddrMode state address).1 8 &&
         state.mem.canRead ((evalAddrMode state address).1 + 8#64) 8) = true
       · simpa only [Bool.and_eq_true] using both
       · have denied := Bool.eq_false_iff.mpr both
         cases alignment : checkAddrSPAligned state address <;>
           simp [Program.evalInst, execInstWithSvc, alignment, MemWidth.bytes, denied,
             State.setStatus] at running
       done)

set_option linter.unusedSimpArgs false in
theorem current_access_authorized {base : Address} {state : State} {instruction : Instr}
    (fetch : (program base).fetchMem state.mem state.pc = some instruction)
    (running : ((program base).evalInst instruction state).status = .Running) :
    ∀ access ∈ instructionAccess state instruction, Authorized state access := by
  intro access event
  change access ∈ ⟨.fetch, state.pc, 4⟩ :: _ at event
  rw [List.mem_cons] at event
  rcases event with rfl | data
  · exact fetched_executable fetch
  · cases instruction <;> simp only [List.not_mem_nil, List.mem_cons, or_false] at data
    case ldr w size signed dst address =>
      subst access
      exact surviving_load w size signed dst address running
    case str size src address =>
      subst access
      exact surviving_store size src address running
    case ldp w signed first second address =>
      have read := surviving_pair w signed first second address running
      rcases data with rfl | rfl
      · exact read.1
      · exact read.2

theorem TracedSteps.start_running {base : Address} {start final : State} {steps : Nat} {trace : List Access}
    (execution : TracedSteps base steps trace start final) (live : final.status = .Running) :
    start.status = .Running := by
  cases execution with
  | done => exact live
  | step _ running _ _ => exact running

inductive CheckedTrace (base : Address) : Nat → List Access → State → State → Prop where
  | done (state : State) : CheckedTrace base 0 [] state state
  | step {state final : State} {steps : Nat} {trace : List Access} {instruction : Instr}
      (site : AtLocalInstruction base state instruction)
      (running : state.status = .Running)
      (fetched : (program base).fetchMem state.mem state.pc = some instruction)
      (authorized : ∀ access ∈ instructionAccess state instruction, Authorized state access)
      (rest : CheckedTrace base steps trace ((program base).evalInst instruction state) final) :
      CheckedTrace base (steps + 1) (instructionAccess state instruction ++ trace) state final

theorem TracedSteps.checked {base : Address} {start final : State} {steps : Nat} {trace : List Access}
    (execution : TracedSteps base steps trace start final) (live : final.status = .Running) :
    CheckedTrace base steps trace start final := by
  induction execution with
  | done => exact .done _
  | step site running fetched remaining ih =>
    exact .step site running fetched (current_access_authorized fetched (remaining.start_running live)) (ih live)

end Snappy.UncompressBlock.ARM64
