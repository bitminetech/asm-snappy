import Arm64.Trusted.ISA.Semantics
import SnappyProofs.FrameCompressSize.EthLib
import SnappyModels.FrameCompressSize

namespace Snappy.FrameCompressSize.ARM64

open Arm64

def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 0) 16),
   .moveWide .W64 .MOVZ (.gpr 3) 65535 0,
   .addSubShift .W64 .ADDS (.gpr 3) (.gpr 2) (.gpr 3) .LSL 0,
   .bCond .CS 36,
   .bitfield .W64 .UBFM (.gpr 3) (.gpr 3) 16 63,
   .bitfield .W64 .UBFM (.gpr 3) (.gpr 3) 61 60,
   .addSubImm .W64 .ADD (.gpr 3) (.gpr 3) 34 false,
   .addSubShift .W64 .ADDS (.gpr 4) (.gpr 2) (.gpr 3) .LSL 0,
   .bCond .CS 16,
   .str .X64 (.gpr 4) (.Offset (.gpr 1) 0),
   .moveWide .W64 .MOVZ (.gpr 0) 0 0,
   .ret (.gpr 30),
   .moveWide .W64 .MOVZ (.gpr 0) 3 0,
   .ret (.gpr 30)]

theorem decode_image : Image.arm64Words.map decode = instructions.map some := by
  decide +kernel

theorem model_add_result (left right : BitVec 64) :
    (AddWithCarry64 left right false).1 = left + right := by
  apply BitVec.eq_of_toNat_eq
  simp only [AddWithCarry64, Bool.false_eq_true, ite_false, BitVec.zero_add, BitVec.truncate_eq_setWidth,
    BitVec.toNat_add, BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 65),
    BitVec.toNat_setWidth]
  have l := left.isLt
  have r := right.isLt
  rw [Nat.mod_eq_of_lt (show right.toNat + left.toNat < 2 ^ 65 by omega)]
  rw [Nat.add_comm]

theorem model_add_carry (left right : BitVec 64) :
    (AddWithCarry64 left right false).2.c = carry left right := by
  apply Bool.eq_iff_iff.mpr
  simp only [AddWithCarry64, Bool.false_eq_true, ite_false, BitVec.zero_add, BitVec.msb_eq_decide,
    BitVec.toNat_add, BitVec.zeroExtend_eq_setWidth,
    BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 65), carry, BitVec.uaddOverflow, decide_eq_true_eq]
  have l := left.isLt
  have r := right.isLt
  rw [Nat.mod_eq_of_lt (show right.toNat + left.toNat < 2 ^ 65 by omega)]
  omega

private theorem model_lsr (old source : BitVec 64) :
    evalBitfield .W64 .UBFM old source 16 63 = source >>> 16 := rfl

private theorem model_lsl (old source : BitVec 64) :
    evalBitfield .W64 .UBFM old source 61 60 = source <<< 3 := rfl

private def path (count : BitVec 64) : List Nat :=
  if carry count 65535 then [0, 1, 2, 3, 12, 13]
  else
    let overhead := (((count + 65535) >>> 16) <<< 3) + 34
    if carry count overhead then [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13]
    else [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

private def evalPath (program : Program) (first : State) (indices : List Nat) : State :=
  indices.foldl (fun state index => program.evalInst instructions[index]! state) first

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
/-- Data effects and return state of the three candidate decoded paths.
A live fetch proof separately connects the indices to the successive PCs. -/
theorem decoded_path_effects (program : Program) (initial : State)
    (readable : initial.mem.canRead (initial.regs.regs 0#5 + 16#64) 8 = true)
    (writable : initial.mem.canWrite (initial.regs.regs 1#5) 8 = true) :
    let count := initial.mem.readSized .X64 false (initial.regs.regs 0#5 + 16#64)
    let final := evalPath program initial (path count)
    let output := checkedWords carry count
    final.readReg64 (.gpr 0) = (if output.isSome then 0 else 3) ∧
    final.mem = (match output with
      | some size => initial.mem.writeSized .X64 (initial.regs.regs 1#5) size
      | none => initial.mem) ∧
    final.sp = initial.sp ∧ final.pc = initial.regs.regs 30#5 ∧ final.status = initial.status := by
  dsimp only
  generalize hCount : initial.mem.readSized .X64 false (initial.regs.regs 0#5 + 16#64) = count
  by_cases round : carry count 65535 = true
  · have roundWord : carry count 65535#64 = true := round
    simp only [path, checkedWords, round, ite_true, evalPath, List.foldl_cons, List.foldl_nil]
    simp only [instructions, List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, State.readReg, State.readReg64, State.writeReg,
      State.writeReg64, State.setPC, State.advancePC, State.setPState, RegFile.write, RegFile.read,
      ConditionHolds, evalAddSub, model_add_result, model_add_carry, shiftVal, shift64,
      readable, hCount, roundWord]
  · have roundWord : ¬ carry count 65535#64 = true := round
    by_cases total : carry count ((((count + 65535) >>> 16) <<< 3) + 34) = true <;>
      simp [path, checkedWords, evalPath]
    all_goals
      have sameOverhead : (((count + 65535#64) >>> 16 <<< 3) + 34#64) =
          (((count + 65535) >>> 16 <<< 3) + 34) := rfl
      simp [instructions, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, State.readReg, State.readReg64, State.writeReg,
        State.writeReg64, State.setPC, State.advancePC, State.setPState, State.setMem, RegFile.write,
        RegFile.read, ConditionHolds, evalAddSub, model_add_result, model_add_carry, shiftVal, shift64,
        readable, writable, hCount, model_lsr, model_lsl, roundWord, total, sameOverhead]

/-- The word-aligned executable image as seen by the ISA decoder. -/
def ImageLoaded (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ index, index < Image.arm64Words.length →
    let address := base + BitVec.ofNat 64 (4 * index)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
      memory.read32 address = Image.arm64Words[index]!

/-- The granted output word and the executable image have disjoint bytes. -/
def OutputDisjoint (base output : BitVec 64) : Prop :=
  ∀ index, index < Image.arm64Words.length →
    ∀ i < 4, ∀ j < 8,
      base + BitVec.ofNat 64 (4 * index) + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j

private theorem write64_cells_outside (memory : Memory) (output address value : BitVec 64)
    (outside : ∀ i < 8, address ≠ output + BitVec.ofNat 64 i) :
    (memory.write64 output value).cells address = memory.cells address := by
  have h0 : address ≠ output + 0#64 := outside 0 (by decide)
  have h1 : address ≠ output + 1#64 := outside 1 (by decide)
  have h2 : address ≠ output + 2#64 := outside 2 (by decide)
  have h3 : address ≠ output + 3#64 := outside 3 (by decide)
  have h4 : address ≠ output + 4#64 := outside 4 (by decide)
  have h5 : address ≠ output + 5#64 := outside 5 (by decide)
  have h6 : address ≠ output + 6#64 := outside 6 (by decide)
  have h7 : address ≠ output + 7#64 := outside 7 (by decide)
  have zero : address ≠ output := by simpa using h0
  simp [Memory.write64, Memory.write8, zero, h1, h2, h3, h4, h5, h6, h7]

private theorem image_write64 {base output value : BitVec 64} {memory : Memory}
    (loaded : ImageLoaded base memory) (disjoint : OutputDisjoint base output) :
    ImageLoaded base (memory.write64 output value) := by
  intro index bound
  let pc := base + BitVec.ofNat 64 (4 * index)
  have cells (i : Nat) (small : i < 4) :
      (memory.write64 output value).cells (pc + BitVec.ofNat 64 i) =
        memory.cells (pc + BitVec.ofNat 64 i) :=
    write64_cells_outside memory output _ value (disjoint index bound i small)
  have h0 : (memory.write64 output value).cells pc = memory.cells pc := by
    simpa using cells 0 (by decide)
  have h1 : (memory.write64 output value).cells (pc + 1#64) = memory.cells (pc + 1#64) :=
    cells 1 (by decide)
  have h2 : (memory.write64 output value).cells (pc + 2#64) = memory.cells (pc + 2#64) :=
    cells 2 (by decide)
  have h3 : (memory.write64 output value).cells (pc + 3#64) = memory.cells (pc + 3#64) :=
    cells 3 (by decide)
  obtain ⟨aligned, execute, same⟩ := loaded index bound
  change memory.canExec pc 4 = true at execute
  change pc.toNat % 4 = 0 ∧ (memory.write64 output value).canExec pc 4 = true ∧
    (memory.write64 output value).read32 pc = Image.arm64Words[index]!
  refine ⟨aligned, ?_, ?_⟩
  · simpa [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc, h0, h1, h2, h3]
      using execute
  · simpa [Memory.read32, Memory.read8, h0, h1, h2, h3] using same

def program (base : BitVec 64) : Program :=
  Program.ofWords base Image.arm64Words [] noSyscalls

theorem load_instruction {base : BitVec 64} {memory : Memory}
    (loaded : ImageLoaded base memory) (index : Nat) (bound : index < Image.arm64Words.length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * index)) =
      some instructions[index]! := by
  obtain ⟨aligned, execute, same⟩ := loaded index bound
  have instructionBound : index < instructions.length := by
    change index < 14
    exact bound
  have decoded := congrArg (fun sequence : List (Option Instr) => sequence[index]?) decode_image
  simp only [List.getElem?_map, List.getElem?_eq_getElem bound,
    List.getElem?_eq_getElem instructionBound, Option.map_some] at decoded
  have codeWord : decode Image.arm64Words[index]! = some instructions[index]! := by
    simpa [getElem!_pos, bound, instructionBound] using Option.some.inj decoded
  have noHook : (program base).externAt? (base + BitVec.ofNat 64 (4 * index)) = none := rfl
  unfold Program.fetchMem
  simp only [noHook, Option.isSome_none, Bool.false_eq_true, ite_false]
  rw [ite_eq_right (fun neq => neq aligned), execute]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, same, codeWord]


private theorem eval_preserves_image {base output : BitVec 64} {state : State} {instruction : Instr}
    (member : instruction ∈ instructions) (loaded : ImageLoaded base state.mem)
    (disjoint : OutputDisjoint base output) (arg : state.regs.regs 1#5 = output) :
    ImageLoaded base ((program base).evalInst instruction state).mem := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact loaded
  · by_cases readable : state.mem.canRead (state.regs.regs 0#5 + 16#64) 8 = true
    · simpa [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
        AddrMode.baseReg, State.readReg64, RegFile.read, readable, State.advancePC, State.writeReg,
        State.writeReg64] using loaded
    · simpa [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
        AddrMode.baseReg, State.readReg64, RegFile.read, readable, State.setStatus] using loaded
  · simp only [Program.evalInst, execInstWithSvc]
    split <;> exact loaded
  · simp only [Program.evalInst, execInstWithSvc]
    split <;> exact loaded
  · by_cases writable : state.mem.canWrite output 8 = true
    · simpa [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
        AddrMode.baseReg, State.readReg64, RegFile.read, arg, writable, State.setMem, Memory.writeSized, State.advancePC]
        using image_write64 (value := state.regs.regs 4#5) loaded disjoint
    · simpa [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
        AddrMode.baseReg, State.readReg64, RegFile.read, arg, writable, State.setStatus] using loaded

private inductive FollowsIndices (program : Program) (base output : BitVec 64) :
    List Nat → State → Prop
  | done (state : State) : FollowsIndices program base output [] state
  | next {index : Nat} {rest : List Nat} {state : State}
      (bound : index < Image.arm64Words.length) (pc : state.pc = base + BitVec.ofNat 64 (4 * index))
      (running : state.status = .Running) (out : state.regs.regs 1#5 = output)
      (more : FollowsIndices program base output rest (program.evalInst instructions[index]! state)) :
      FollowsIndices program base output (index :: rest) state

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem decoded_path_follows_indices (program : Program) (initial : State)
    (running : initial.status = .Running)
    (readable : initial.mem.canRead (initial.regs.regs 0#5 + 16#64) 8 = true)
    (writable : initial.mem.canWrite (initial.regs.regs 1#5) 8 = true) :
    let count := initial.mem.readSized .X64 false (initial.regs.regs 0#5 + 16#64)
    FollowsIndices program initial.pc (initial.regs.regs 1#5) (path count) initial := by
  dsimp only
  generalize hCount : initial.mem.readSized .X64 false (initial.regs.regs 0#5 + 16#64) = count
  have sameOverhead : (((count + 65535#64) >>> 16 <<< 3) + 34#64) =
    (((count + 65535) >>> 16 <<< 3) + 34) := rfl
  by_cases round : carry count 65535 = true
  · have roundWord : carry count 65535#64 = true := round
    simp only [path, round, ite_true]
    repeat' first | apply FollowsIndices.next | exact FollowsIndices.done _
    all_goals first | decide | rfl | (
      try simp only [instructions, List.getElem!_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
        AddrMode.baseReg, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
        State.setPC, State.advancePC, State.setPState, RegFile.write, RegFile.read, ConditionHolds,
        evalAddSub, model_add_result, model_add_carry, shiftVal, shift64, readable, hCount, roundWord,
        running, BitVec.add_assoc])
  · have roundWord : ¬ carry count 65535#64 = true := round
    by_cases total : carry count ((((count + 65535) >>> 16) <<< 3) + 34) = true <;>
      simp only [path, round, total, ite_true, ite_false]
    all_goals repeat' first | apply FollowsIndices.next | exact FollowsIndices.done _
    all_goals first | decide | rfl | (
      try simp only [instructions, List.getElem!_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
        AddrMode.baseReg, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
        State.setPC, State.advancePC, State.setPState, State.setMem, RegFile.write, RegFile.read,
        ConditionHolds, evalAddSub, model_add_result, model_add_carry, shiftVal, shift64,
        readable, writable, hCount, model_lsr, model_lsl, roundWord, total, sameOverhead,
        running, BitVec.add_assoc])

set_option maxRecDepth 16384 in
theorem replay_indices {base output : BitVec 64} (indices : List Nat) (current : State)
    (loaded : ImageLoaded base current.mem) (disjoint : OutputDisjoint base output)
    (follows : FollowsIndices (program base) base output indices current) :
    Steps (program base) current (evalPath (program base) current indices) := by
  induction indices generalizing current with
  | nil => exact .refl current
  | cons index rest ih =>
    cases follows with
    | next bound pc run out more =>
      have fetched := load_instruction loaded index bound
      have step := Step.exec run (pc ▸ fetched)
      have ibound : index < instructions.length := by
        change index < 14
        exact bound
      have member : instructions[index]! ∈ instructions := by
        rw [getElem!_pos instructions index ibound]
        exact List.getElem_mem ibound
      have loadedAfter := eval_preserves_image member loaded disjoint out
      exact .step step (ih _ loadedAfter more)

set_option maxRecDepth 16384 in
theorem executes (initial : State) (running : initial.status = .Running)
    (readable : initial.mem.canRead (initial.regs.regs 0#5 + 16#64) 8 = true)
    (writable : initial.mem.canWrite (initial.regs.regs 1#5) 8 = true)
    (loaded : ImageLoaded initial.pc initial.mem)
    (disjoint : OutputDisjoint initial.pc (initial.regs.regs 1#5)) :
    let count := initial.mem.readSized .X64 false (initial.regs.regs 0#5 + 16#64)
    let final := evalPath (program initial.pc) initial (path count)
    let output := checkedWords carry count
    Steps (program initial.pc) initial final ∧
    final.readReg64 (.gpr 0) = (if output.isSome then 0 else 3) ∧
    final.mem = (match output with
      | some size => initial.mem.writeSized .X64 (initial.regs.regs 1#5) size
      | none => initial.mem) ∧
    final.sp = initial.sp ∧ final.pc = initial.regs.regs 30#5 ∧ final.status = .Running := by
  have follows := decoded_path_follows_indices (program initial.pc) initial running readable writable
  have trace := replay_indices _ initial loaded disjoint follows
  obtain ⟨status, memory, stack, pc, state⟩ :=
    decoded_path_effects (program initial.pc) initial readable writable
  exact ⟨trace, status, memory, stack, pc, state.trans running⟩


/-- State components outside the architectural effects of the sizing routine. -/
private def stableState (s : State) : State :=
  { s with
    regs := RegFile.empty
    pc := 0
    pstate := PState.zero
    mem := Memory.empty
    status := .Running }

/-- The instruction sequence preserves every register outside its four scratch
and result registers, and every other architectural state component except its
PC, condition flags, output memory, and running status. In particular SP, all
SIMD registers, and the operating-system interaction trace remain unchanged. -/
structure PreservesState (initial final : State) : Prop where
  stable : stableState final = stableState initial
  registers : ∀ index : BitVec 5, index ≠ 0 → index ≠ 2 → index ≠ 3 → index ≠ 4 →
    final.regs.regs index = initial.regs.regs index

private theorem PreservesState.trans {first middle final : State}
    (p : PreservesState first middle) (q : PreservesState middle final) : PreservesState first final :=
  ⟨q.stable.trans p.stable, fun i h0 h2 h3 h4 =>
    (q.registers i h0 h2 h3 h4).trans (p.registers i h0 h2 h3 h4)⟩

set_option linter.unusedSimpArgs false in
private theorem instruction_preserves_state (program : Program) (s : State) {instruction : Instr}
    (member : instruction ∈ instructions) : PreservesState s (program.evalInst instruction s) := by
  have raw (i : BitVec 5) (h0 : i ≠ 0) (h2 : i ≠ 2) (h3 : i ≠ 3) (h4 : i ≠ 4) :
      i ≠ 0#5 ∧ i ≠ 2#5 ∧ i ≠ 3#5 ∧ i ≠ 4#5 := ⟨h0, h2, h3, h4⟩
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | (constructor
       · simp [stableState, Program.evalInst, execInstWithSvc, State.advancePC, State.setPState,
           State.setPC, State.writeReg, State.writeReg64, evalAddSub]
       · intro i h0 h2 h3 h4
         obtain ⟨h0, h2, h3, h4⟩ := raw i h0 h2 h3 h4
         simp [Program.evalInst, execInstWithSvc, State.advancePC, State.setPState,
           State.setPC, State.writeReg, State.writeReg64, RegFile.write, evalAddSub, h0, h2, h3, h4]
       done)
    | (by_cases branch : ConditionHolds .CS s.pstate = true <;> constructor
       all_goals
         first
         | (intro i _ _ _ _
            simp [Program.evalInst, execInstWithSvc, State.advancePC, State.setPC, branch])
         | simp [stableState, Program.evalInst, execInstWithSvc, State.advancePC, State.setPC, branch]
       done)
    | (by_cases liveRead : s.mem.canRead (s.regs.regs 0#5 + 16#64) 8 = true <;>
         constructor
       all_goals
         first
         | (intro i h0 h2 h3 h4
            obtain ⟨h0, h2, h3, h4⟩ := raw i h0 h2 h3 h4
            simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
              checkRegSPAligned, AddrMode.baseReg, State.readReg64, RegFile.read, State.advancePC,
              State.setStatus, State.writeReg, State.writeReg64, RegFile.write, liveRead,
              h0, h2, h3, h4])
         | simp [stableState, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
             checkRegSPAligned, AddrMode.baseReg, State.readReg64, RegFile.read, State.advancePC,
             State.setStatus, State.writeReg, State.writeReg64, liveRead]
       done)
    | (by_cases liveWrite : s.mem.canWrite (s.regs.regs 1#5) 8 = true <;>
         constructor
       all_goals
         first
         | (intro i _ _ _ _
            simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
              checkRegSPAligned, AddrMode.baseReg, State.readReg64, RegFile.read, State.advancePC,
              State.setStatus, State.setMem, liveWrite])
         | simp [stableState, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
             checkRegSPAligned, AddrMode.baseReg, State.readReg64, RegFile.read, State.advancePC,
             State.setStatus, State.setMem, liveWrite]
       done)

private theorem path_registers_preserved {program : Program} {base output : BitVec 64}
    {indices : List Nat} {state : State} (trace : FollowsIndices program base output indices state) :
    PreservesState state (evalPath program state indices) := by
  induction trace with
  | done => exact ⟨rfl, fun _ _ _ _ _ => rfl⟩
  | @next index rest s bound pc running out more ih =>
    have ibound : index < instructions.length := by
      change index < 14
      exact bound
    have member : instructions[index]! ∈ instructions := by
      rw [getElem!_pos instructions index ibound]
      exact List.getElem_mem ibound
    exact (instruction_preserves_state program s member).trans ih

set_option maxRecDepth 16384 in
theorem preserves_abi_and_effects (initial : State) (running : initial.status = .Running)
    (readable : initial.mem.canRead (initial.regs.regs 0#5 + 16#64) 8 = true)
    (writable : initial.mem.canWrite (initial.regs.regs 1#5) 8 = true) :
    let count := initial.mem.readSized .X64 false (initial.regs.regs 0#5 + 16#64)
    let final := evalPath (program initial.pc) initial (path count)
    PreservesState initial final :=
  path_registers_preserved (decoded_path_follows_indices (program initial.pc) initial running readable writable)


/-- The platform grants the function access to the header and output
independently of the count described in the header. -/
structure Entry (initial : State) : Prop where
  running : initial.status = .Running
  loaded : ImageLoaded initial.pc initial.mem
  inputAligned : (initial.regs.regs 0#5).toNat % 8 = 0
  outputAligned : (initial.regs.regs 1#5).toNat % 8 = 0
  inputExtent : (initial.regs.regs 0#5).toNat + 24 ≤ 2 ^ 64
  outputExtent : (initial.regs.regs 1#5).toNat + 8 ≤ 2 ^ 64
  headerReadable : initial.mem.canRead (initial.regs.regs 0#5) 24 = true
  outputWritable : initial.mem.canWrite (initial.regs.regs 1#5) 8 = true
  headerValid : HeaderFieldsValid (initial.mem.read64 (initial.regs.regs 0#5))
    (initial.mem.read64 (initial.regs.regs 0#5 + 8#64))
    (initial.mem.read64 (initial.regs.regs 0#5 + 16#64))
  separateCode : OutputDisjoint initial.pc (initial.regs.regs 1#5)
  separateHeader :
    ∀ i < 24, ∀ j < 8, initial.regs.regs 0#5 + BitVec.ofNat 64 i ≠
      initial.regs.regs 1#5 + BitVec.ofNat 64 j

private theorem suffixPerm (memory : Memory) (accepts : Option Perm → Bool)
    (skip size : Nat) (address : BitVec 64)
    (h : memory.allPerm accepts address (skip + size) = true) :
    memory.allPerm accepts (address + BitVec.ofNat 64 skip) size = true := by
  induction skip generalizing address with
  | zero =>
    simpa using h
  | succ skip ih =>
    rw [Nat.succ_add, Memory.allPerm] at h
    have remaining := (Bool.and_eq_true_iff.mp h).2
    rw [Nat.add_comm skip 1, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact ih _ remaining

private theorem suffixNotLazy (memory : Memory) (skip size : Nat) (address : BitVec 64)
    (h : memory.allNoLazyFree address (skip + size) = true) :
    memory.allNoLazyFree (address + BitVec.ofNat 64 skip) size = true := by
  induction skip generalizing address with
  | zero =>
    simpa using h
  | succ skip ih =>
    rw [Nat.succ_add, Memory.allNoLazyFree] at h
    have remaining := (Bool.and_eq_true_iff.mp h).2
    rw [Nat.add_comm skip 1, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact ih _ remaining

theorem Entry.countReadable {initial : State} (entry : Entry initial) :
    initial.mem.canRead (initial.regs.regs 0#5 + 16#64) 8 = true := by
  have ⟨permissions, stable⟩ := Bool.and_eq_true_iff.mp entry.headerReadable
  exact Bool.and_eq_true_iff.mpr
    ⟨suffixPerm initial.mem (·.r) 16 8 _ permissions, suffixNotLazy initial.mem 16 8 _ stable⟩

/-- Exact count of instructions retired using the pinned transition relation. -/
inductive StepsWithCount (program : Program) : Nat → State → State → Prop
  | done (state) : StepsWithCount program 0 state state
  | next {count first after final} (step : Step program first after)
      (tail : StepsWithCount program count after final) :
      StepsWithCount program (count + 1) first final

private theorem replay_counted {base output : BitVec 64} (indices : List Nat) (current : State)
    (loaded : ImageLoaded base current.mem) (disjoint : OutputDisjoint base output)
    (follows : FollowsIndices (program base) base output indices current) :
    StepsWithCount (program base) indices.length current (evalPath (program base) current indices) := by
  induction indices generalizing current with
  | nil => exact .done current
  | cons index rest ih =>
    cases follows with
    | next bound pc run out more =>
      have fetched := load_instruction loaded index bound
      have step := Step.exec run (pc ▸ fetched)
      have ibound : index < instructions.length := by
        change index < 14
        exact bound
      have member : instructions[index]! ∈ instructions := by
        rw [getElem!_pos instructions index ibound]
        exact List.getElem_mem ibound
      have loadedAfter := eval_preserves_image member loaded disjoint out
      exact .next step (ih _ loadedAfter more)

private theorem path_length (count : BitVec 64) : (path count).length ≤ 12 := by
  unfold path
  split
  · decide
  · dsimp only
    split <;> decide

theorem output_matches_reference (count address : BitVec 64) (memory : Memory) :
    let outcome := checkedWords carry count
    let result := SnappyReference.frameCompressSize count.toNat
    (if outcome.isSome then (0 : BitVec 64) else 3) =
      (match result with | .ok _ => 0 | .error _ => 3) ∧
    (match outcome with | some size => memory.writeSized .X64 address size | none => memory) =
      (match result with
        | .ok size => memory.writeSized .X64 address (BitVec.ofNat 64 size)
        | .error _ => memory) := by
  dsimp only
  rw [← checkedWords_agrees_with_reference count]
  cases checkedWords carry count <;> simp [BitVec.ofNat_toNat]

set_option maxRecDepth 16384 in
theorem instruction_bound (initial : State) (entry : Entry initial) :
    let count := initial.mem.readSized .X64 false (initial.regs.regs 0#5 + 16#64)
    let final := evalPath (program initial.pc) initial (path count)
    ∃ steps ≤ 12, StepsWithCount (program initial.pc) steps initial final := by
  let count := initial.mem.readSized .X64 false (initial.regs.regs 0#5 + 16#64)
  have execution := decoded_path_follows_indices (program initial.pc) initial entry.running
    entry.countReadable entry.outputWritable
  exact ⟨(path count).length, path_length count,
    replay_counted (path count) initial entry.loaded entry.separateCode execution⟩

inductive AccessKind where
  | fetch | read | write
  deriving DecidableEq

structure Access where
  kind : AccessKind
  address : BitVec 64
  width : Nat
  deriving DecidableEq

private def dataOperand : Instr → Option (AccessKind × AddrMode × Nat)
  | .ldr _ size _ _ mode => some (.read, mode, size.bytes)
  | .str size _ mode => some (.write, mode, size.bytes)
  | _ => none

private def dataAccess (instruction : Instr) (state : State) : List Access :=
  match dataOperand instruction with
  | none => []
  | some (kind, mode, width) => [⟨kind, (evalAddrMode state mode).1, width⟩]

private def indexedDataOperand (index : Nat) : Option (AccessKind × AddrMode × Nat) :=
  if index = 0 then some (.read, .Offset (.gpr 0) 16, 8)
  else if index = 9 then some (.write, .Offset (.gpr 1) 0, 8)
  else none

private theorem data_operand_indexed :
    ∀ index : Fin 14, dataOperand instructions[index.val]! = indexedDataOperand index.val := by
  decide +kernel

private def observed (program : Program) (state : State) (indices : List Nat) : List Access :=
  match indices with
  | [] => []
  | index :: tail =>
    let instruction := instructions[index]!
    ⟨.fetch, state.pc, 4⟩ :: dataAccess instruction state ++
      observed program (program.evalInst instruction state) tail

/-- The architectural trace derived from the decoded memory operands and
from the PC of each simulated ISA state. -/
def accessTrace (initial : State) : List Access :=
  observed (program initial.pc) initial
    (path (initial.mem.read64 (initial.regs.regs 0#5 + 16#64)))

private def expectedTail (base output : BitVec 64) : List Nat → List Access
  | [] => []
  | index :: tail =>
    let fetch := ⟨.fetch, base + BitVec.ofNat 64 (4 * index), 4⟩
    fetch :: (if index = 9 then [⟨.write, output, 8⟩] else []) ++ expectedTail base output tail

private theorem observed_tail {program : Program} {base output : BitVec 64}
    {indices : List Nat} {state : State}
    (follows : FollowsIndices program base output indices state) (noRead : 0 ∉ indices) :
    observed program state indices = expectedTail base output indices := by
  induction follows with
  | done => rfl
  | @next index tail state bound pc running out more ih =>
    have notFirst : index ≠ 0 := by
      intro eq
      subst index
      exact noRead (by simp)
    have tailNoRead : 0 ∉ tail := fun member => noRead (List.mem_cons_of_mem index member)
    have ds := data_operand_indexed ⟨index, by exact bound⟩
    rw [observed, expectedTail, pc, ih tailNoRead, dataAccess, ds]
    by_cases isStore : index = 9
    · simp [indexedDataOperand, isStore, evalAddrMode, State.readReg64, RegFile.read, out]
    · simp [indexedDataOperand, notFirst, isStore]

private theorem tail_has_no_read (count : BitVec 64) : 0 ∉ (path count).tail := by
  unfold path
  split
  · decide
  · dsimp only
    split <;> decide

private theorem path_head (count : BitVec 64) : path count = 0 :: (path count).tail := by
  by_cases roundingOverflow : carry count 65535#64 = true
  · simp [path, roundingOverflow]
  · by_cases sizeOverflow : carry count ((((count + 65535#64) >>> 16) <<< 3) + 34#64) = true <;>
      simp [path, roundingOverflow, sizeOverflow]

set_option maxRecDepth 16384 in
/-- Every observed load and store comes from the count field and output word,
respectively. The tail has only instruction fetches and, on success, one store. -/
theorem access_trace_shape (initial : State) (entry : Entry initial) :
    let count := initial.mem.read64 (initial.regs.regs 0#5 + 16#64)
    accessTrace initial = ⟨.fetch, initial.pc, 4⟩ ::
      ⟨.read, initial.regs.regs 0#5 + 16#64, 8⟩ ::
      expectedTail initial.pc (initial.regs.regs 1#5) (path count).tail := by
  let count := initial.mem.read64 (initial.regs.regs 0#5 + 16#64)
  have trace := decoded_path_follows_indices (program initial.pc) initial entry.running
    entry.countReadable entry.outputWritable
  change FollowsIndices (program initial.pc) initial.pc (initial.regs.regs 1#5) (path count) initial at trace
  rw [path_head count] at trace
  cases trace with
  | next bound pc running out more =>
    have tail := observed_tail more (tail_has_no_read count)
    change observed (program initial.pc) initial (path count) = _
    calc
      observed (program initial.pc) initial (path count) =
          observed (program initial.pc) initial (0 :: (path count).tail) :=
        congrArg (observed (program initial.pc) initial) (path_head count)
      _ = _ := by
        rw [observed, tail]
        simp [instructions, dataAccess, dataOperand, evalAddrMode, State.readReg64, RegFile.read, count]

/-- Architectural fetch and data-access traces depend on the public code and
argument addresses and the public count field. -/
theorem access_trace_public (left right : State) (leftEntry : Entry left) (rightEntry : Entry right)
    (code : left.pc = right.pc)
    (input : left.regs.regs 0#5 = right.regs.regs 0#5)
    (output : left.regs.regs 1#5 = right.regs.regs 1#5)
    (count : left.mem.read64 (left.regs.regs 0#5 + 16#64) =
      right.mem.read64 (right.regs.regs 0#5 + 16#64)) :
    accessTrace left = accessTrace right := by
  rw [access_trace_shape left leftEntry, access_trace_shape right rightEntry]
  rw [count, code, input, output]


/-- An address lies in a byte range based at `base`. The external caller
establishes that the granted ranges do not wrap on the target. -/
def InRange (base : BitVec 64) (width : Nat) (address : BitVec 64) : Prop :=
  ∃ offset < width, address = base + BitVec.ofNat 64 offset

def CodeByte (initial : State) : BitVec 64 → Prop :=
  InRange initial.pc (4 * Image.arm64Words.length)

def HeaderByte (initial : State) : BitVec 64 → Prop :=
  InRange (initial.regs.regs 0#5) 24

def OutputByte (initial : State) : BitVec 64 → Prop :=
  InRange (initial.regs.regs 1#5) 8

/-- Public, read-only code and header and the exclusive output are the only
allowed regions for the function's architectural accesses. -/
def WithinGrants (initial : State) (access : Access) : Prop :=
  ∀ i < access.width,
    let address := access.address + BitVec.ofNat 64 i
    match access.kind with
    | .fetch => CodeByte initial address
    | .read => HeaderByte initial address
    | .write => OutputByte initial address

/-- The caller's ownership obligations for concurrent live accesses. Another
invocation may read shared header or code bytes. Its writes avoid those bytes,
and all its accesses avoid the exclusive output of this invocation. -/
def PermittedConcurrentAccess (initial : State) (other : Access) : Prop :=
  ∀ j < other.width,
    let address := other.address + BitVec.ofNat 64 j
    ¬OutputByte initial address ∧
      (other.kind = .write → ¬CodeByte initial address ∧ ¬HeaderByte initial address)

def Conflicts (access other : Access) : Prop :=
  ∃ i < access.width, ∃ j < other.width,
    access.address + BitVec.ofNat 64 i = other.address + BitVec.ofNat 64 j ∧
      (access.kind = .write ∨ other.kind = .write)

private theorem compatible {initial : State} {access other : Access}
    (within : WithinGrants initial access) (permitted : PermittedConcurrentAccess initial other) :
    ¬ Conflicts access other := by
  rintro ⟨i, iBound, j, jBound, same, writes⟩
  have used := within i iBound
  obtain ⟨output, readOnly⟩ := permitted j jBound
  rw [← same] at output readOnly
  cases accessKind : access.kind with
  | fetch =>
    have otherWrites : other.kind = .write := by simpa [accessKind] using writes
    exact (readOnly otherWrites).1 (by simpa [accessKind] using used)
  | read =>
    have otherWrites : other.kind = .write := by simpa [accessKind] using writes
    exact (readOnly otherWrites).2 (by simpa [accessKind] using used)
  | write =>
    exact output (by simpa [accessKind] using used)

private theorem fetch_grant (initial : State) (index : Nat) (bound : index < Image.arm64Words.length) :
    WithinGrants initial ⟨.fetch, initial.pc + BitVec.ofNat 64 (4 * index), 4⟩ := by
  intro i iBound
  refine ⟨4 * index + i, ?_, ?_⟩
  · change i < 4 at iBound
    change index < 14 at bound
    change 4 * index + i < 56
    omega
  · simp only [BitVec.ofNat_add, BitVec.add_assoc]

private theorem load_grant (initial : State) :
    WithinGrants initial ⟨.read, initial.regs.regs 0#5 + 16#64, 8⟩ := by
  intro i iBound
  change i < 8 at iBound
  refine ⟨16 + i, by omega, ?_⟩
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem store_grant (initial : State) :
    WithinGrants initial ⟨.write, initial.regs.regs 1#5, 8⟩ :=
  fun i bound => ⟨i, bound, rfl⟩

private theorem path_tail_in_image (count : BitVec 64) {index : Nat}
    (member : index ∈ (path count).tail) : index < Image.arm64Words.length := by
  change index < 14
  unfold path at member
  split at member
  · simp at member
    omega
  · dsimp only at member
    split at member <;> simp at member <;> omega

private theorem expected_tail_grants (initial : State) (indices : List Nat)
    (inImage : ∀ index ∈ indices, index < Image.arm64Words.length)
    (access : Access) (member : access ∈ expectedTail initial.pc (initial.regs.regs 1#5) indices) :
    WithinGrants initial access := by
  induction indices with
  | nil => contradiction
  | cons index tail ih =>
    rw [expectedTail, List.cons_append] at member
    rcases List.mem_cons.mp member with first | rest
    · subst access
      exact fetch_grant initial index (inImage index (List.mem_cons_self))
    · rcases List.mem_append.mp rest with write | later
      · by_cases store : index = 9
        · have exactWrite : access = ⟨.write, initial.regs.regs 1#5, 8⟩ := by
            simpa [store] using write
          exact exactWrite.symm ▸ store_grant initial
        · simp [store] at write
      · exact ih (fun k inside => inImage k (List.mem_cons_of_mem index inside)) later

theorem access_within_grants (initial : State) (entry : Entry initial) {access : Access}
    (member : access ∈ accessTrace initial) : WithinGrants initial access := by
  rw [access_trace_shape initial entry] at member
  rcases List.mem_cons.mp member with first | rest
  · subst access
    simpa using fetch_grant initial 0 (by decide +kernel)
  · rcases List.mem_cons.mp rest with load | tail
    · exact load.symm ▸ load_grant initial
    · exact expected_tail_grants initial _ (fun _ inside => path_tail_in_image _ inside) access tail

/-- For every permitted concurrent memory access, the core's trace is
conflict-free under the caller's ownership discipline. -/
theorem concurrent_access_safe (initial : State) (entry : Entry initial) (access other : Access)
    (emitted : access ∈ accessTrace initial) (permitted : PermittedConcurrentAccess initial other) :
    ¬ Conflicts access other :=
  compatible (access_within_grants initial entry emitted) permitted


/-- The platform guarantees the caller's continuation and the call's stack
alignment. Validity and lifetime of the input, output, and code grants are
supplied by the external caller. -/
structure CallEntry (initial : State) : Prop extends Entry initial where
  codeExtent : initial.pc.toNat + 4 * Image.arm64Words.length ≤ 2 ^ 64
  stackAligned : initial.sp.toNat % 16 = 0
  returnAligned : (initial.regs.regs 30#5).toNat % 4 = 0
  returnExecutable : initial.mem.canExec (initial.regs.regs 30#5) 4 = true
  returnOutside : ¬ CodeByte initial (initial.regs.regs 30#5)

private def Result (initial final : State) (count : BitVec 64) : Prop :=
  let result := SnappyReference.frameCompressSize count.toNat
  final.readReg64 (.gpr 0) = (match result with | .ok _ => 0 | .error _ => 3) ∧
  final.mem = (match result with
    | .ok size => initial.mem.writeSized .X64 (initial.regs.regs 1#5) (BitVec.ofNat 64 size)
    | .error _ => initial.mem)

/-- The number of instructions that retire before the core returns. -/
def instructionCount (initial : State) : Nat :=
  (path (initial.mem.read64 (initial.regs.regs 0#5 + 16#64))).length

set_option maxRecDepth 16384 in
private theorem runs_to_return (initial : State) (entry : Entry initial) :
    let count := initial.mem.readSized .X64 false (initial.regs.regs 0#5 + 16#64)
    StepsWithCount (program initial.pc) (instructionCount initial) initial
      (evalPath (program initial.pc) initial (path count)) := by
  let count := initial.mem.readSized .X64 false (initial.regs.regs 0#5 + 16#64)
  have execution := decoded_path_follows_indices (program initial.pc) initial entry.running
    entry.countReadable entry.outputWritable
  exact replay_counted (path count) initial entry.loaded entry.separateCode execution

/-- The ARM64 core call uses a shared read-only header and executable image,
and holds the writable output exclusively through return. The architectural
trace exposes the addresses and the public count. -/
structure CallResult (initial final : State) (entry : CallEntry initial) : Prop where
  steps : StepsWithCount (program initial.pc) (instructionCount initial) initial final
  abi : PreservesState initial final
  returns : final.pc = initial.regs.regs 30#5 ∧ final.status = .Running
  result : Result initial final (initial.mem.readSized .X64 false (initial.regs.regs 0#5 + 16#64))
  writeFootprint : ∀ address, (∀ i < 8, address ≠ initial.regs.regs 1#5 + BitVec.ofNat 64 i) →
    final.mem.cells address = initial.mem.cells address
  accessShape : accessTrace initial = ⟨.fetch, initial.pc, 4⟩ ::
    ⟨.read, initial.regs.regs 0#5 + 16#64, 8⟩ ::
    expectedTail initial.pc (initial.regs.regs 1#5)
      (path (initial.mem.read64 (initial.regs.regs 0#5 + 16#64))).tail
  publicTrace : ∀ (other : State), Entry other →
    initial.pc = other.pc → initial.regs.regs 0#5 = other.regs.regs 0#5 →
    initial.regs.regs 1#5 = other.regs.regs 1#5 →
    initial.mem.read64 (initial.regs.regs 0#5 + 16#64) =
      other.mem.read64 (other.regs.regs 0#5 + 16#64) →
    accessTrace initial = accessTrace other

set_option maxRecDepth 16384 in
theorem callable (initial : State) (entry : CallEntry initial) :
    ∃ final, CallResult initial final entry := by
  let count := initial.mem.readSized .X64 false (initial.regs.regs 0#5 + 16#64)
  let final := evalPath (program initial.pc) initial (path count)
  obtain ⟨status, mem, _, pc, running⟩ :=
    decoded_path_effects (program initial.pc) initial entry.countReadable entry.outputWritable
  refine ⟨final, {
    steps := runs_to_return initial entry.toEntry
    abi := preserves_abi_and_effects initial entry.running entry.countReadable entry.outputWritable
    returns := ⟨pc, running.trans entry.running⟩
    result := ?_
    writeFootprint := ?_
    accessShape := access_trace_shape initial entry.toEntry
    publicTrace := fun other => access_trace_public initial other entry.toEntry }⟩
  · unfold Result
    rw [← checkedWords_agrees_with_reference count]
    cases result : checkedWords carry (initial.mem.readSized .X64 false (initial.regs.regs 0#5 + 16#64)) with
    | none =>
      rw [result] at status mem
      exact ⟨status, mem⟩
    | some size =>
      rw [result] at status mem
      exact ⟨status, (by simpa only [Option.map_some, BitVec.ofNat_toNat, BitVec.setWidth_eq] using mem)⟩
  · intro address apart
    cases result : checkedWords carry (initial.mem.readSized .X64 false (initial.regs.regs 0#5 + 16#64)) with
    | none =>
      rw [result] at mem
      exact congrArg (fun memory : Memory => memory.cells address) mem
    | some size =>
      rw [result] at mem
      change final.mem = initial.mem.write64 (initial.regs.regs 1#5) size at mem
      change final.mem.cells address = initial.mem.cells address
      rw [mem]
      exact write64_cells_outside initial.mem _ _ size apart

private theorem no_hooks (base pc : BitVec 64) : (program base).externAt? pc = none := rfl

theorem isolated_step_deterministic (base : BitVec 64) {initial left right : State}
    (first : Step (program base) initial left) (second : Step (program base) initial right) :
    left = right := by
  cases first <;> cases second <;> simp_all [no_hooks]

theorem isolated_run_deterministic (base : BitVec 64) {count : Nat} {initial left right : State}
    (first : StepsWithCount (program base) count initial left)
    (second : StepsWithCount (program base) count initial right) : left = right := by
  induction first generalizing right with
  | done =>
    cases second
    rfl
  | next step remaining ih =>
    cases second with
    | next otherStep otherRemaining =>
      have coincide := isolated_step_deterministic base step otherStep
      cases coincide
      exact ih otherRemaining



def ReferencePostcondition (initial final : State) : Prop :=
  Result initial final (initial.mem.readSized .X64 false (initial.regs.regs 0#5 + 16#64))

def CompletedRun (initial final : State) (steps : Nat) (trace : List Access) : Prop :=
  steps = instructionCount initial ∧ trace = accessTrace initial ∧
    StepsWithCount (program initial.pc) steps initial final

def FramePostcondition (initial final : State) (trace : List Access) : Prop :=
  (∀ address, (∀ i < 8, address ≠ initial.regs.regs 1#5 + BitVec.ofNat 64 i) →
    final.mem.cells address = initial.mem.cells address) ∧
  (∀ access ∈ trace, WithinGrants initial access) ∧
  (∀ access ∈ trace, ∀ other, PermittedConcurrentAccess initial other → ¬ Conflicts access other)

def ABIPostcondition (initial final : State) : Prop :=
  PreservesState initial final ∧ final.pc = initial.regs.regs 30#5 ∧ final.status = .Running

def EffectsPostcondition (initial final : State) : Prop :=
  final.trace = initial.trace ∧ final.fs = initial.fs ∧ final.oracleIdx = initial.oracleIdx

def PublicEq (left right : State) : Prop :=
  left.pc = right.pc ∧ left.regs.regs 0#5 = right.regs.regs 0#5 ∧
    left.regs.regs 1#5 = right.regs.regs 1#5 ∧ left.regs.regs 30#5 = right.regs.regs 30#5 ∧
    left.mem.read64 (left.regs.regs 0#5 + 16#64) = right.mem.read64 (right.regs.regs 0#5 + 16#64)

/-- Only unrelated memory may vary between the two calls. In particular
permissions and data in the caller's grants are kept fixed. -/
structure ProtectedEq (left right : State) : Prop where
  cpu : { left with mem := Memory.empty } = { right with mem := Memory.empty }
  grants : ∀ address, CodeByte left address ∨ HeaderByte left address ∨ OutputByte left address →
    left.mem.cells address = right.mem.cells address

def OutcomeEq (left right : State) : Prop :=
  left.readReg64 (.gpr 0) = right.readReg64 (.gpr 0) ∧ left.pc = right.pc ∧
    left.status = right.status ∧ left.regs.regs 1#5 = right.regs.regs 1#5 ∧
    ∀ i < 8, left.mem.read8 (left.regs.regs 1#5 + BitVec.ofNat 64 i) =
      right.mem.read8 (right.regs.regs 1#5 + BitVec.ofNat 64 i)

private theorem header_read_eq {left right : State} (hProtect : ProtectedEq left right)
    (address : BitVec 64) (inside : HeaderByte left address) :
    left.mem.read8 address = right.mem.read8 address := by
  simp only [Memory.read8, hProtect.grants address (.inr (.inl inside))]

theorem ProtectedEq.publicView {left right : State} (hProtect : ProtectedEq left right) :
    PublicEq left right := by
  have regs := congrArg State.regs hProtect.cpu
  have pc := congrArg State.pc hProtect.cpu
  change left.regs = right.regs at regs
  change left.pc = right.pc at pc
  refine ⟨pc, congrArg (·.regs 0#5) regs, congrArg (·.regs 1#5) regs,
    congrArg (·.regs 30#5) regs, ?_⟩
  rw [← regs]
  let a := left.regs.regs 0#5 + 16#64
  have read (i : Nat) (bound : i < 8) :
      left.mem.read8 (a + BitVec.ofNat 64 i) = right.mem.read8 (a + BitVec.ofNat 64 i) := by
    apply header_read_eq hProtect
    refine ⟨16 + i, by omega, ?_⟩
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  change left.mem.read64 a = right.mem.read64 a
  have h0 : left.mem.read8 (a + 0#64) = right.mem.read8 (a + 0#64) := read 0 (by decide)
  have h1 : left.mem.read8 (a + 1#64) = right.mem.read8 (a + 1#64) := read 1 (by decide)
  have h2 : left.mem.read8 (a + 2#64) = right.mem.read8 (a + 2#64) := read 2 (by decide)
  have h3 : left.mem.read8 (a + 3#64) = right.mem.read8 (a + 3#64) := read 3 (by decide)
  have h4 : left.mem.read8 (a + 4#64) = right.mem.read8 (a + 4#64) := read 4 (by decide)
  have h5 : left.mem.read8 (a + 5#64) = right.mem.read8 (a + 5#64) := read 5 (by decide)
  have h6 : left.mem.read8 (a + 6#64) = right.mem.read8 (a + 6#64) := read 6 (by decide)
  have h7 : left.mem.read8 (a + 7#64) = right.mem.read8 (a + 7#64) := read 7 (by decide)
  simp only [Memory.read64, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem read8_after_same_write8 (left right : Memory) (base address : BitVec 64)
    (value : BitVec 8) (prior : left.read8 address = right.read8 address) :
    (left.write8 base value).read8 address = (right.write8 base value).read8 address := by
  by_cases same : address = base
  · simp [Memory.read8, Memory.write8, same]
  · simpa [Memory.read8, Memory.write8, same] using prior

private theorem read8_after_same_write64 (left right : Memory) (base address value : BitVec 64)
    (prior : left.read8 address = right.read8 address) :
    (left.write64 base value).read8 address = (right.write64 base value).read8 address := by
  unfold Memory.write64
  repeat' apply read8_after_same_write8
  exact prior

private theorem preserves_output_pointer {initial final : State} (preserved : PreservesState initial final) :
    final.regs.regs 1#5 = initial.regs.regs 1#5 :=
  preserved.registers 1#5 (by decide) (by decide) (by decide) (by decide)

theorem reference_outcomes_equal {left right leftFinal rightFinal : State}
    (hProtect : ProtectedEq left right)
    (leftResult : ReferencePostcondition left leftFinal)
    (rightResult : ReferencePostcondition right rightFinal)
    (leftABI : ABIPostcondition left leftFinal)
    (rightABI : ABIPostcondition right rightFinal) :
    OutcomeEq leftFinal rightFinal := by
  obtain ⟨_, _, output, returnAddress, count⟩ := hProtect.publicView
  obtain ⟨leftStatus, leftMemory⟩ := leftResult
  obtain ⟨rightStatus, rightMemory⟩ := rightResult
  have countWord : left.mem.readSized .X64 false (left.regs.regs 0#5 + 16#64) =
      right.mem.readSized .X64 false (right.regs.regs 0#5 + 16#64) := count
  rw [← countWord] at rightStatus rightMemory
  have pointerLeft := preserves_output_pointer leftABI.1
  have pointerRight := preserves_output_pointer rightABI.1
  refine ⟨leftStatus.trans rightStatus.symm, leftABI.2.1.trans (returnAddress.trans rightABI.2.1.symm),
    leftABI.2.2.trans rightABI.2.2.symm, pointerLeft.trans (output.trans pointerRight.symm), ?_⟩
  intro i bound
  rw [pointerLeft, pointerRight, ← output, leftMemory, rightMemory]
  let address := left.regs.regs 1#5 + BitVec.ofNat 64 i
  have bytes :
      left.mem.read8 address = right.mem.read8 address := by
    simp only [Memory.read8, hProtect.grants address (.inr (.inr ⟨i, bound, rfl⟩))]
  cases SnappyReference.frameCompressSize
      (left.mem.readSized .X64 false (left.regs.regs 0#5 + 16#64)).toNat with
  | error => exact bytes
  | ok size =>
    simpa only [Memory.writeSized, ← output] using
      read8_after_same_write64 left.mem right.mem (left.regs.regs 1#5) address (BitVec.ofNat 64 size) bytes

theorem entry_has_completed_run (initial : State) (entry : CallEntry initial) :
    ∃ final steps trace, CompletedRun initial final steps trace := by
  obtain ⟨final, result⟩ := callable initial entry
  exact ⟨final, instructionCount initial, accessTrace initial, rfl, rfl, result.steps⟩

theorem completed_run_correct {initial final : State} {steps : Nat} {trace : List Access}
    (entry : CallEntry initial) (run : CompletedRun initial final steps trace) :
    steps ≤ 12 ∧ ReferencePostcondition initial final ∧ FramePostcondition initial final trace ∧
      ABIPostcondition initial final ∧ EffectsPostcondition initial final := by
  obtain ⟨witness, result⟩ := callable initial entry
  obtain ⟨count, observed, execution⟩ := run
  subst steps
  subst trace
  have same := isolated_run_deterministic initial.pc result.steps execution
  subst final
  have traceSame := congrArg State.trace result.abi.stable
  have fsSame := congrArg State.fs result.abi.stable
  have oracleSame := congrArg State.oracleIdx result.abi.stable
  change witness.trace = initial.trace at traceSame
  change witness.fs = initial.fs at fsSame
  change witness.oracleIdx = initial.oracleIdx at oracleSame
  exact ⟨path_length _, result.result,
    ⟨result.writeFootprint, fun _ member => access_within_grants initial entry.toEntry member,
      fun a member b permitted => concurrent_access_safe initial entry.toEntry a b member permitted⟩,
    ⟨result.abi, result.returns⟩,
    ⟨traceSame, fsSame, oracleSame⟩⟩

theorem completed_run_public {left right leftFinal rightFinal : State}
    {leftSteps rightSteps : Nat} {leftTrace rightTrace : List Access}
    (leftEntry : CallEntry left) (rightEntry : CallEntry right) (hPublic : PublicEq left right)
    (leftRun : CompletedRun left leftFinal leftSteps leftTrace)
    (rightRun : CompletedRun right rightFinal rightSteps rightTrace) :
    leftSteps = rightSteps ∧ leftTrace = rightTrace := by
  obtain ⟨code, input, output, _, count⟩ := hPublic
  obtain ⟨lSteps, lTrace, _⟩ := leftRun
  obtain ⟨rSteps, rTrace, _⟩ := rightRun
  have sameCounts := congrArg (fun n => (path n).length) count
  change instructionCount left = instructionCount right at sameCounts
  have sameTrace := access_trace_public left right leftEntry.toEntry rightEntry.toEntry code input output count
  exact ⟨lSteps.trans (sameCounts.trans rSteps.symm), lTrace.trans (sameTrace.trans rTrace.symm)⟩

theorem completed_run_isolated {left right leftFinal rightFinal : State}
    {leftSteps rightSteps : Nat} {leftTrace rightTrace : List Access}
    (leftEntry : CallEntry left) (rightEntry : CallEntry right) (hProtect : ProtectedEq left right)
    (leftRun : CompletedRun left leftFinal leftSteps leftTrace)
    (rightRun : CompletedRun right rightFinal rightSteps rightTrace) :
    leftSteps = rightSteps ∧ leftTrace = rightTrace ∧ OutcomeEq leftFinal rightFinal := by
  have ⟨count, trace⟩ := completed_run_public leftEntry rightEntry hProtect.publicView leftRun rightRun
  have ⟨_, leftResult, _, leftABI, _⟩ := completed_run_correct leftEntry leftRun
  have ⟨_, rightResult, _, rightABI, _⟩ := completed_run_correct rightEntry rightRun
  exact ⟨count, trace, reference_outcomes_equal hProtect leftResult rightResult leftABI rightABI⟩

private def returnsAt (index : Nat) : Bool :=
  match instructions[index]! with
  | .ret _ => true
  | _ => false

private def returnsAtEnd : List Nat → Bool
  | [] => false
  | [index] => returnsAt index
  | index :: next :: tail => !returnsAt index && returnsAtEnd (next :: tail)

/-- Every certified path stops at its first RET. -/
theorem path_returns_at_end (count : BitVec 64) :
    returnsAtEnd (path count) = true := by
  unfold path
  split
  · decide +kernel
  · dsimp only
    split <;> decide +kernel

end Snappy.FrameCompressSize.ARM64
