import SnappyProofs.UncompressBlock.ARM64InstructionClass

import SnappyProofs.UncompressBlock.ARM64Authorization
import SnappyProofs.UncompressBlock.ARM64MemoryRelation

namespace Snappy.UncompressBlock.ARM64

open Arm64

structure StateRefines (restricted original : State) : Prop where
  core : { restricted with mem := original.mem } = original
  memory : MemoryRefines restricted.mem original.mem

private theorem read_reg_mem (state : State) (memory : Memory) (reg : Reg) :
    ({ state with mem := memory } : State).readReg64 reg = state.readReg64 reg := by
  cases reg <;> rfl

private theorem read_mem_width (state : State) (memory : Memory) (width : Width) (reg : Reg) :
    ({ state with mem := memory } : State).readReg width reg = state.readReg width reg := by
  cases width <;> simp [State.readReg, State.readReg32, read_reg_mem]

private theorem addr_mem (state : State) (memory : Memory) (address : AddrMode) :
    evalAddrMode { state with mem := memory } address = evalAddrMode state address := by
  cases address <;> simp [evalAddrMode, read_reg_mem]

private theorem aligned_mem (state : State) (memory : Memory) (address : AddrMode) :
    checkAddrSPAligned { state with mem := memory } address = checkAddrSPAligned state address := by
  cases address <;> rfl

private theorem fetch_refines {base : Address} {state : State} {memory : Memory} {instruction : Instr}
    (related : MemoryRefines state.mem memory)
    (fetched : (program base).fetchMem state.mem state.pc = some instruction) :
    (program base).fetchMem memory state.pc = some instruction := by
  have canFetch := fetched_executable fetched
  obtain ⟨executable, values⟩ := related.executable canFetch
  have decodeWord : state.mem.read32 state.pc = memory.read32 state.pc := by
    have lane0 : state.mem.read8 (state.pc + 0#64) = memory.read8 (state.pc + 0#64) := values 0 (by decide)
    have lane1 : state.mem.read8 (state.pc + 1#64) = memory.read8 (state.pc + 1#64) := values 1 (by decide)
    have lane2 : state.mem.read8 (state.pc + 2#64) = memory.read8 (state.pc + 2#64) := values 2 (by decide)
    have lane3 : state.mem.read8 (state.pc + 3#64) = memory.read8 (state.pc + 3#64) := values 3 (by decide)
    simp only [Memory.read32, lane0, lane1, lane2, lane3]
  simpa only [Program.fetchMem, canFetch, executable, decodeWord] using fetched

private theorem accesses_mem (state : State) (memory : Memory) (instruction : Instr) :
    instructionAccess { state with mem := memory } instruction = instructionAccess state instruction := by
  cases instruction <;> simp [instructionAccess, addr_mem]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
private theorem load_refines {base : Address} {state : State} {memory : Memory} (w : Width) (size : MemWidth) (signed : Bool) (dst : Reg) (addr : AddrMode)
    (related : MemoryRefines state.mem memory)
    (running : ((program base).evalInst (.ldr w size signed dst addr) state).status = .Running) :
    StateRefines ((program base).evalInst (.ldr w size signed dst addr) state)
      ((program base).evalInst (.ldr w size signed dst addr) { state with mem := memory }) := by
  have readable := surviving_load w size signed dst addr running
  obtain ⟨originalRead, bytes⟩ := related.readable readable
  have loaded := readSized_eq_of_lanes size signed bytes
  have aligned : checkAddrSPAligned state addr = true := by
    cases h : checkAddrSPAligned state addr
    · simp [Program.evalInst, execInstWithSvc, State.setStatus, h] at running
    · rfl
  simp only [Program.evalInst, execInstWithSvc, execLdr, aligned_mem, aligned, addr_mem,
    readable, originalRead, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [loaded]
  cases offset : (evalAddrMode state addr).2 with
  | none => exact ⟨rfl, related⟩
  | some wb => rcases wb with ⟨register, value⟩; exact ⟨rfl, related⟩

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
private theorem store_refines {base : Address} {state : State} {memory : Memory} (size : MemWidth) (src : Reg) (addr : AddrMode)
    (related : MemoryRefines state.mem memory)
    (running : ((program base).evalInst (.str size src addr) state).status = .Running) :
    StateRefines ((program base).evalInst (.str size src addr) state)
      ((program base).evalInst (.str size src addr) { state with mem := memory }) := by
  have writable := surviving_store size src addr running
  have originalWrite := related.writable writable
  have aligned : checkAddrSPAligned state addr = true := by
    cases h : checkAddrSPAligned state addr
    · simp [Program.evalInst, execInstWithSvc, State.setStatus, h] at running
    · rfl
  simp only [Program.evalInst, execInstWithSvc, execStr, aligned_mem, aligned, addr_mem,
    writable, originalWrite, Bool.not_true, Bool.false_eq_true, ite_false, read_reg_mem]
  cases offset : (evalAddrMode state addr).2 with
  | none => exact ⟨rfl, related.writeSized _ _ _⟩
  | some wb => rcases wb with ⟨register, value⟩; exact ⟨rfl, related.writeSized _ _ _⟩

def pairSize (w : Width) (signed : Bool) : MemWidth :=
  if signed then .W32 else match w with | .W32 => .W32 | .W64 => .X64

def pairWidth (w : Width) (signed : Bool) : Width := if signed then .W64 else w

def pairFinish (state : State) (writeback : Option (Reg × Address)) (width : Width)
    (first second : Reg) (firstValue secondValue : Address) : State :=
  let next := match writeback with | some (base, updated) => state.writeReg64 base updated | none => state
  ((next.writeReg width first firstValue).writeReg width second secondValue).advancePC

private theorem pairFinish_refines (state : State) (memory : Memory) (writeback : Option (Reg × Address))
    (width : Width) (first second : Reg) (firstValue secondValue : Address)
    (related : MemoryRefines state.mem memory) :
    StateRefines (pairFinish state writeback width first second firstValue secondValue)
      (pairFinish { state with mem := memory } writeback width first second firstValue secondValue) := by
  rcases writeback with _ | ⟨reg, value⟩
  · exact ⟨rfl, related⟩
  · exact ⟨rfl, related⟩

theorem pair_evaluates (base : Address) (state : State) (w : Width) (signed : Bool)
    (first second : Reg) (addr : AddrMode) (aligns : checkAddrSPAligned state addr = true)
    (ea : Address) (writeback : Option (Reg × BitVec 64))
    (address : evalAddrMode state addr = (ea, writeback))
    (firstRead : state.mem.canRead ea (pairSize w signed).bytes = true)
    (secondRead : state.mem.canRead (ea + BitVec.ofNat 64 (pairSize w signed).bytes) (pairSize w signed).bytes = true) :
    (program base).evalInst (.ldp w signed first second addr) state =
      pairFinish state writeback (pairWidth w signed) first second
        (state.mem.readSized (pairSize w signed) signed ea)
        (state.mem.readSized (pairSize w signed) signed (ea + BitVec.ofNat 64 (pairSize w signed).bytes)) := by
  rcases writeback with _ | ⟨reg, value⟩ <;> cases w <;> cases signed <;>
    simp [pairSize, MemWidth.bytes] at firstRead secondRead <;>
    simp [Program.evalInst, execInstWithSvc, aligns, address, pairSize, MemWidth.bytes,
      firstRead, secondRead, pairFinish, pairWidth]

theorem pair_size (w : Width) (signed : Bool) :
    (pairSize w signed).bytes = (if signed || w == .W32 then 4 else 8) := by
  cases w <;> cases signed <;> rfl

private theorem pair_refines {base : Address} {state : State} {memory : Memory}
    (w : Width) (signed : Bool) (first second : Reg) (addr : AddrMode)
    (related : MemoryRefines state.mem memory)
    (running : ((program base).evalInst (.ldp w signed first second addr) state).status = .Running) :
    StateRefines ((program base).evalInst (.ldp w signed first second addr) state)
      ((program base).evalInst (.ldp w signed first second addr) { state with mem := memory }) := by
  let ea := (evalAddrMode state addr).1
  let writeback := (evalAddrMode state addr).2
  have addrEq : evalAddrMode state addr = (ea, writeback) := rfl
  have originalAddr : evalAddrMode { state with mem := memory } addr = (ea, writeback) := addr_mem _ _ _
  have align : checkAddrSPAligned state addr = true := by
    cases h : checkAddrSPAligned state addr
    · simp [Program.evalInst, execInstWithSvc, State.setStatus, h] at running
    · rfl
  have originalAlign : checkAddrSPAligned { state with mem := memory } addr = true :=
    (aligned_mem _ _ _).trans align
  have readable := surviving_pair w signed first second addr running
  have limits : state.mem.canRead ea (pairSize w signed).bytes = true ∧
      state.mem.canRead (ea + BitVec.ofNat 64 (pairSize w signed).bytes) (pairSize w signed).bytes = true := by
    rw [pair_size]
    exact readable
  obtain ⟨originalFirst, firstView⟩ := related.readable limits.1
  obtain ⟨originalSecond, secondView⟩ := related.readable limits.2
  have firstValue := readSized_eq_of_lanes (pairSize w signed) signed firstView
  have secondValue := readSized_eq_of_lanes (pairSize w signed) signed secondView
  rw [pair_evaluates base state w signed first second addr align ea writeback addrEq limits.1 limits.2,
    pair_evaluates base { state with mem := memory } w signed first second addr
      originalAlign ea writeback originalAddr originalFirst originalSecond, firstValue, secondValue]
  exact pairFinish_refines state memory writeback (pairWidth w signed) first second _ _ related

set_option maxRecDepth 32768 in
set_option linter.unusedSimpArgs false in
private theorem eval_refines {base : Address} {state : State} {memory : Memory} (instruction : Instr)
    (allowed : permitted instruction = true)
    (related : MemoryRefines state.mem memory)
    (running : ((program base).evalInst instruction state).status = .Running) :
    StateRefines ((program base).evalInst instruction state)
      ((program base).evalInst instruction { state with mem := memory }) := by
  cases local_instruction_of_permitted allowed
  case ldr w size signed dst addr => exact load_refines w size signed dst addr related running
  case str size src addr => exact store_refines size src addr related running
  case ldp w signed first second addr => exact pair_refines w signed first second addr related running
  case cbz width isNonZero rt offset =>
    cases isNonZero <;> cases branch : state.readReg width rt == 0#64 <;>
      simp only [Program.evalInst, execInstWithSvc, read_mem_width, branch,
        Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false,
        bne_self_eq_false] <;>
      exact ⟨rfl, related⟩
  all_goals
    simp only [Program.evalInst, execInstWithSvc, execAddSubImm, execAddSubShift, execLogicalImm,
      execLogicalShift, execMoveWide, execBitfield, execDataProc2, read_reg_mem, read_mem_width]
    first
    | exact ⟨rfl, related⟩
    | (split <;> exact ⟨rfl, related⟩)

private theorem AtLocalInstruction.overlay {base : Address} {state : State} {instruction : Instr}
    (site : AtLocalInstruction base state instruction) (memory : Memory) :
    AtLocalInstruction base { state with mem := memory } instruction := site

/-- A restricted-memory replay also runs against every larger memory
satisfying the byte/permission relation, with precisely the same trace. -/
theorem CheckedTrace.lift {base : Address} {restricted final original : State}
    {steps : Nat} {trace : List Access}
    (execution : CheckedTrace base steps trace restricted final) (related : StateRefines restricted original)
    (live : final.status = .Running) :
    ∃ lifted, TracedSteps base steps trace original lifted ∧ StateRefines final lifted := by
  induction execution generalizing original with
  | done =>
    exact ⟨original, .done _, related⟩
  | @step state ending steps trace instruction site running fetched authorized rest ih =>
    let originalState := { state with mem := original.mem }
    have same : originalState = original := related.core
    have runningNext : ((program base).evalInst instruction state).status = .Running := by
      cases rest with
      | done => exact live
      | step _ running _ _ _ => exact running
    have allowed : permitted instruction = true := by
      obtain ⟨index, inside, _, decodedAt⟩ := site
      have check := permitted_image ⟨index, inside⟩
      simpa [decodedAt] using check
    have next := eval_refines instruction allowed related.memory runningNext
    obtain ⟨lifted, tail, liftRelated⟩ := ih next live
    have actualFetch := fetch_refines (state := state) related.memory fetched
    have ran := TracedSteps.step (site.overlay original.mem) running actualFetch tail
    rw [accesses_mem] at ran
    refine ⟨lifted, ?_, liftRelated⟩
    rw [← same]
    exact ran

end Snappy.UncompressBlock.ARM64
