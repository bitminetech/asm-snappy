import SnappyProofs.UncompressBlock.ARM64CopyField

namespace Snappy.UncompressBlock.ARM64

open Arm64

private def copyTagCompare : Instr := .addSubImm .W32 .SUBS .xzr (.gpr 8) 1 false
private def copyTagBranch : Instr := .bCond .NE 36

private theorem copy_tag_decode :
    decoded 46 = some copyTagCompare ∧ decoded 47 = some copyTagBranch := by
  decide +kernel

private def copyTagCompared (state : State) : State :=
  { state with
    pstate := (AddWithCarry32 ((state.regs.regs 8#5).truncate 32) (~~~1#32) true).2,
    pc := state.pc + 4 }

def copyTagDispatched (base : Address) (state : State) : State :=
  { copyTagCompared state with pc := base + (if (state.regs.regs 8#5).truncate 32 = 1#32 then 192#64 else 224#64) }

private theorem copy_tag_compare (base : Address) (state : State) :
    (program base).evalInst copyTagCompare state = copyTagCompared state := by
  simp [Program.evalInst, execInstWithSvc, copyTagCompare, copyTagCompared, evalAddSub,
    State.readReg, State.readReg32, State.readReg64, State.writeReg, State.writeReg64,
    State.advancePC, State.setPState, RegFile.read]

private theorem copy_tag_branch (base : Address) (state : State) (pc : state.pc = base + 184#64) :
    (program base).evalInst copyTagBranch (copyTagCompared state) = copyTagDispatched base state := by
  have zero (word : BitVec 32) : (AddWithCarry32 word 4294967294#32 true).2.z =
      (word == 1#32) := subtract_zero32 word 1#32
  by_cases one : (state.regs.regs 8#5).truncate 32 = 1#32 <;>
    simp [Program.evalInst, execInstWithSvc, copyTagBranch, copyTagDispatched, copyTagCompared,
      ConditionHolds, State.setPC, State.advancePC, zero, one, pc, BitVec.add_assoc]

/-- Select the one-byte offset parser or the shared two- or four-byte parser
from the two bits already extracted by the tag dispatcher. -/
theorem replay_copy_tag_dispatch {base : Address} {state : State}
    (running : state.status = .Running) (loaded : ImageLoaded base state.mem) (pc : state.pc = base + 184#64) :
    ∃ trace, TracedSteps base 2 trace state (copyTagDispatched base state) := by
  have compare := TracedSteps.single (by decide : 46 < 95) copy_tag_decode.1 running loaded pc
  rw [copy_tag_compare] at compare
  let current := copyTagCompared state
  have currentPC : current.pc = base + 188#64 := by
    change state.pc + 4#64 = _
    simp [pc, BitVec.add_assoc]
  have currentRunning : current.status = .Running := running
  have currentLoaded : ImageLoaded base current.mem := loaded
  have branch := TracedSteps.single (by decide : 47 < 95) copy_tag_decode.2
    currentRunning currentLoaded currentPC
  rw [copy_tag_branch base state pc] at branch
  exact ⟨_, compare.append branch⟩

private def wideTagInstructions : List Instr :=
  [.bitfield .W64 .UBFM (.gpr 9) (.gpr 7) 2 63,
   .addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false,
   .addSubShift .W64 .SUB (.gpr 11) (.gpr 3) (.gpr 2) .LSL 0,
   .addSubImm .W32 .SUBS .xzr (.gpr 8) 2 false, .bCond .NE 20]

private theorem wide_tag_decode :
    ∀ index : Fin 5, decoded (56 + index.val) = some wideTagInstructions[index.val]! := by
  decide +kernel

def wideCopyLengthBits (state : State) : Address := (state.regs.regs 7#5 >>> 2) + 1

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1500000 in
private theorem wide_tag_pc (base : Address) (state : State) (index : Nat)
    (inside : index < 5) (pc : state.pc = base + 224#64) :
    let after := evaluatePrefix base wideTagInstructions state index
    after.pc = base + BitVec.ofNat 64 (4 * (56 + index)) ∧ after.mem = state.mem ∧
      after.status = state.status := by
  have indices : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 := by omega
  rcases indices with rfl | rfl | rfl | rfl | rfl <;>
    simp [evaluatePrefix, wideTagInstructions, Program.evalInst, execInstWithSvc, State.advancePC,
      State.readReg64, State.readReg, State.readReg32, State.writeReg, State.writeReg64, State.setPState,
      evalAddSub, RegFile.read, RegFile.write, pc, BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1500000 in
private theorem wide_tag_effect (base : Address) (state : State) (pc : state.pc = base + 224#64) :
    let after := evaluatePrefix base wideTagInstructions state 5
    after.pc = base + (if (state.regs.regs 8#5).truncate 32 = 2#32 then 244#64 else 260#64) ∧
      after.regs.regs 9#5 = wideCopyLengthBits state ∧
      after.regs.regs 11#5 = state.regs.regs 3#5 - state.regs.regs 2#5 ∧
      after.mem = state.mem ∧ after.status = state.status := by
  have zero (word : BitVec 32) : (AddWithCarry32 word 4294967293#32 true).2.z =
      (word == 2#32) := subtract_zero32 word 2#32
  have sameOp : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
  by_cases two : (state.regs.regs 8#5).truncate 32 = 2#32 <;>
    simp [evaluatePrefix, wideTagInstructions, Program.evalInst, execInstWithSvc, State.advancePC,
      State.setPC, State.readReg64, State.readReg, State.readReg32, State.writeReg, State.writeReg64,
      State.setPState, evalAddSub, evalBitfield, add_word, subtract_word, shiftVal, shift64, RegFile.read,
      RegFile.write, wideCopyLengthBits, ConditionHolds, pc, zero, sameOp, two, BitVec.add_assoc]

set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
private theorem wide_tag_keeps_register (base : Address) (state : State) (index : BitVec 5)
    (pc : state.pc = base + 224#64) (len : index ≠ 9#5) (remain : index ≠ 11#5) :
    (evaluatePrefix base wideTagInstructions state 5).regs.regs index = state.regs.regs index := by
  have zero (word : BitVec 32) : (AddWithCarry32 word 4294967293#32 true).2.z =
      (word == 2#32) := subtract_zero32 word 2#32
  by_cases two : (state.regs.regs 8#5).truncate 32 = 2#32 <;>
    simp [evaluatePrefix, wideTagInstructions, Program.evalInst, execInstWithSvc, State.advancePC,
      State.setPC, State.readReg64, State.readReg, State.readReg32, State.writeReg, State.writeReg64,
      State.setPState, evalAddSub, RegFile.read, RegFile.write, ConditionHolds, pc, zero, two, len, remain]

/-- The wide-offset dispatch records the common copy length and remaining
input before selecting the two- or four-byte bounds check. -/
theorem replay_copy_wide_dispatch {base : Address} {state : State}
    (running : state.status = .Running) (loaded : ImageLoaded base state.mem) (pc : state.pc = base + 224#64) :
    ∃ after trace, TracedSteps base 5 trace state after ∧
      after.pc = base + (if (state.regs.regs 8#5).truncate 32 = 2#32 then 244#64 else 260#64) ∧
      after.regs.regs 9#5 = wideCopyLengthBits state ∧
      after.regs.regs 11#5 = state.regs.regs 3#5 - state.regs.regs 2#5 ∧
      after.mem = state.mem ∧ after.status = .Running ∧
      (∀ index : BitVec 5, index ≠ 9#5 → index ≠ 11#5 → after.regs.regs index = state.regs.regs index) := by
  have each (index : Nat) (inside : index < wideTagInstructions.length) :
      decoded (56 + index) = some wideTagInstructions[index]! := wide_tag_decode ⟨index, inside⟩
  obtain ⟨trace, path⟩ := replay_fixed_prefix 5 (by decide) each (by decide) (by
    intro index inside
    obtain ⟨pos, mem, live⟩ := wide_tag_pc base state index inside pc
    exact ⟨live.trans running, mem.symm ▸ loaded, pos⟩)
  obtain ⟨target, length, available, mem, live⟩ := wide_tag_effect base state pc
  exact ⟨_, trace, path, target, length, available, mem, live.trans running,
    fun index => wide_tag_keeps_register base state index pc⟩

end Snappy.UncompressBlock.ARM64
