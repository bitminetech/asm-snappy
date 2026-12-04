import SnappyProofs.UncompressBlock.ARM64Memory

namespace Snappy.UncompressBlock.ARM64

open Arm64

private theorem perm_append (memory : Memory) (accepts : Option Perm → Bool)
    (address : Address) (first second : Nat) :
    memory.allPerm accepts address (first + second) =
      (memory.allPerm accepts address first &&
        memory.allPerm accepts (address + BitVec.ofNat 64 first) second) := by
  induction first generalizing address with
  | zero => simp [Memory.allPerm]
  | succ first ih =>
    have offset : address + BitVec.ofNat 64 (first + 1) =
        address + 1#64 + BitVec.ofNat 64 first := by
      rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 first) 1#64]
    rw [Nat.succ_add, Memory.allPerm, ih, offset]
    simp [Memory.allPerm, Bool.and_assoc]

private theorem stable_append (memory : Memory) (address : Address) (first second : Nat) :
    memory.allNoLazyFree address (first + second) =
      (memory.allNoLazyFree address first &&
        memory.allNoLazyFree (address + BitVec.ofNat 64 first) second) := by
  induction first generalizing address with
  | zero => simp [Memory.allNoLazyFree]
  | succ first ih =>
    have offset : address + BitVec.ofNat 64 (first + 1) =
        address + 1#64 + BitVec.ofNat 64 first := by
      rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 first) 1#64]
    rw [Nat.succ_add, Memory.allNoLazyFree, ih, offset]
    simp [Memory.allNoLazyFree, Bool.and_assoc]

theorem can_read_split (memory : Memory) (address : Address) (first second : Nat)
    (granted : memory.canRead address (first + second) = true) :
    memory.canRead address first = true ∧
      memory.canRead (address + BitVec.ofNat 64 first) second = true := by
  change (memory.allPerm (·.r) address (first + second) &&
    memory.allNoLazyFree address (first + second)) = true at granted
  rw [perm_append, stable_append] at granted
  simp only [Bool.and_eq_true] at granted
  exact ⟨Bool.and_eq_true_iff.mpr ⟨granted.1.1, granted.2.1⟩,
    Bool.and_eq_true_iff.mpr ⟨granted.1.2, granted.2.2⟩⟩

private theorem no_carry_add (left right : BitVec 64) :
    (AddWithCarry64 left right false).1 = left + right := by
  apply BitVec.eq_of_toNat_eq
  simp only [AddWithCarry64, Bool.false_eq_true, ite_false, BitVec.zero_add, BitVec.truncate_eq_setWidth,
    BitVec.toNat_add, BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 65), BitVec.toNat_setWidth]
  have l := left.isLt
  have r := right.isLt
  rw [Nat.mod_eq_of_lt (show right.toNat + left.toNat < 2 ^ 65 by omega), Nat.add_comm]

def prelude : List Instr :=
  [.ldp .W64 false (.gpr 2) (.gpr 3) (.Offset (.gpr 0) 0),
   .addSubShift .W64 .ADD (.gpr 3) (.gpr 2) (.gpr 3) .LSL 0,
   .ldp .W64 false (.gpr 4) (.gpr 5) (.Offset (.gpr 1) 0),
   .addSubShift .W64 .ADD (.gpr 5) (.gpr 4) (.gpr 5) .LSL 0,
   .logicalShift .W64 .ORR (.gpr 6) .xzr (.gpr 4) .LSL 0]

theorem prelude_decodes : ∀ index : Fin 5, decoded index.val = some prelude[index.val]! := by
  decide +kernel

def evalPrelude (state : State) : State :=
  prelude.foldl (fun current instruction => (program state.pc).evalInst instruction current) state

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
theorem prelude_values {initial : State} (entry : CallEntry initial) :
    let after := evalPrelude initial
    after.pc = initial.pc + 20 ∧ after.status = .Running ∧ after.mem = initial.mem ∧
      after.readReg64 (.gpr 2) = sourceBase initial ∧
      after.readReg64 (.gpr 3) = sourceBase initial + BitVec.ofNat 64 (sourceSize initial) ∧
      after.readReg64 (.gpr 4) = outputBase initial ∧
      after.readReg64 (.gpr 5) = outputBase initial + BitVec.ofNat 64 (outputSize initial) ∧
      after.readReg64 (.gpr 6) = outputBase initial := by
  obtain ⟨in1, in2⟩ := can_read_split initial.mem (sourceSpan initial) 8 8 entry.sourceSpanReadable
  obtain ⟨out1, out2⟩ := can_read_split initial.mem (outputSpan initial) 8 8 entry.outputSpanReadable
  change initial.mem.canRead (initial.regs.regs 0#5) 8 = true at in1
  change initial.mem.canRead (initial.regs.regs 0#5 + 8#64) 8 = true at in2
  change initial.mem.canRead (initial.regs.regs 1#5) 8 = true at out1
  change initial.mem.canRead (initial.regs.regs 1#5 + 8#64) 8 = true at out2
  simp [evalPrelude, prelude, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setPC, State.advancePC, State.setPState, RegFile.write, RegFile.read,
    evalAddSub, shiftVal, shift64, evalLogical, no_carry_add, in1, in2, out1, out2, entry.running,
    sourceBase, sourceSize, sourceSpan, outputBase, outputSize, outputSpan, Memory.readSized,
    BitVec.add_assoc]


def preludePrefix (state : State) (instructions : Nat) : State :=
  (prelude.take instructions).foldl
    (fun current instruction => (program state.pc).evalInst instruction current) state

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
theorem prelude_prefix_state {initial : State} (entry : CallEntry initial) (index : Nat)
    (inside : index ≤ 5) :
    let after := preludePrefix initial index
    after.pc = initial.pc + BitVec.ofNat 64 (4 * index) ∧
      after.status = .Running ∧ after.mem = initial.mem := by
  obtain ⟨in1, in2⟩ := can_read_split initial.mem (sourceSpan initial) 8 8 entry.sourceSpanReadable
  obtain ⟨out1, out2⟩ := can_read_split initial.mem (outputSpan initial) 8 8 entry.outputSpanReadable
  change initial.mem.canRead (initial.regs.regs 0#5) 8 = true at in1
  change initial.mem.canRead (initial.regs.regs 0#5 + 8#64) 8 = true at in2
  change initial.mem.canRead (initial.regs.regs 1#5) 8 = true at out1
  change initial.mem.canRead (initial.regs.regs 1#5 + 8#64) 8 = true at out2
  have small : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 := by omega
  rcases small with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [preludePrefix, prelude, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, State.readReg, State.readReg64, State.writeReg,
      State.writeReg64, State.setPC, State.advancePC, State.setPState, RegFile.write, RegFile.read,
      evalAddSub, shiftVal, shift64, evalLogical, no_carry_add, in1, in2, out1, out2, entry.running,
      BitVec.add_assoc]

theorem prelude_prefix_next (state : State) (index : Nat) (inside : index < 5) :
    preludePrefix state (index + 1) = (program state.pc).evalInst prelude[index]! (preludePrefix state index) := by
  change index < prelude.length at inside
  unfold preludePrefix
  rw [List.take_succ_eq_append_getElem inside, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, getElem!_pos prelude index inside]

end Snappy.UncompressBlock.ARM64
