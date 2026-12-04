import Arm64.Trusted.ISA.Semantics
import SnappyProofs.FrameCompressSize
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

end Snappy.FrameCompressSize.ARM64
