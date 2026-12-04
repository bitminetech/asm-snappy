import SnappyProofs.UncompressBlock.ARM64InstructionClass

import SnappyProofs.UncompressBlock.ARM64Authorization
import SnappyProofs.UncompressBlock.ARM64MemoryRelation

namespace Snappy.UncompressBlock.ARM64

open Arm64

def CoversWrite (access : Access) (address : Address) : Prop :=
  access.kind = .write ∧ Region access.base access.bytes address

def StoresAt (accesses : List Access) (address : Address) : Prop :=
  ∃ access ∈ accesses, CoversWrite access address

structure StepMemory (before after : State) (accesses : List Access) : Prop where
  permissions : PermissionsUnchanged before after
  outside : ∀ address, ¬ StoresAt accesses address → after.mem.cells address = before.mem.cells address

private theorem unchanged_memory {before after : State} {accesses : List Access}
    (unchanged : after.mem = before.mem) : StepMemory before after accesses :=
  ⟨fun _ => congrArg (fun m : Memory => m.perm _) unchanged,
    fun _ _ => congrArg (fun m : Memory => m.cells _) unchanged⟩

private theorem stored_memory (before : State) (size : MemWidth) (base value : Address)
    (after : State) (memory : after.mem = before.mem.writeSized size base value)
    (accesses : List Access) (event : ⟨.write, base, size.bytes⟩ ∈ accesses) :
    StepMemory before after accesses := by
  refine ⟨fun address => ?_, fun address outside => ?_⟩
  · rw [memory, sized_permissions]
  · rw [memory]
    exact writeSized_outside_cells _ _ _ _ _ (fun written => outside ⟨_, event, rfl, written⟩)

set_option maxRecDepth 32768 in
set_option linter.unusedSimpArgs false in
theorem step_memory (base : Address) (state : State) (instruction : Instr)
    (allowed : permitted instruction = true) :
    StepMemory state ((program base).evalInst instruction state) (instructionAccess state instruction) := by
  cases local_instruction_of_permitted allowed
  case str size src addr =>
    let effective := (evalAddrMode state addr).1
    simp only [Program.evalInst, execInstWithSvc, execStr]
    split
    · exact unchanged_memory rfl
    · split
      · exact unchanged_memory rfl
      · have event : ⟨.write, effective, size.bytes⟩ ∈ instructionAccess state (.str size src addr) := by
          simp [instructionAccess, effective]
        cases written : (evalAddrMode state addr).2 with
        | none =>
          simp only [written]
          exact stored_memory state size effective _ _ rfl _ event
        | some wb =>
          rcases wb with ⟨baseReg, updated⟩
          simp only [written]
          exact stored_memory state size effective _ _ rfl _ event
  case ldr w size signed dst addr =>
    simp only [Program.evalInst, execInstWithSvc, execLdr]
    split
    · exact unchanged_memory rfl
    · split
      · exact unchanged_memory rfl
      · cases address : (evalAddrMode state addr).2 with
        | none => simp only [address]; exact unchanged_memory rfl
        | some wb =>
          rcases wb with ⟨r, val⟩
          simp only [address]
          exact unchanged_memory rfl
  case ldp w signed first second addr =>
    cases signed <;> cases w <;>
      simp only [Program.evalInst, execInstWithSvc, execLdp, Bool.false_eq_true, ite_false, ite_true] <;>
      split <;>
      first
      | exact unchanged_memory rfl
      | (split
         · exact unchanged_memory rfl
         · cases address : (evalAddrMode state addr).2 with
           | none => simp only [address]; exact unchanged_memory rfl
           | some wb =>
             rcases wb with ⟨r, val⟩
             simp only [address]
             exact unchanged_memory rfl)
  case cbz width isNonZero rt offset =>
    cases isNonZero <;> cases branch : state.readReg width rt == 0#64 <;>
      simp only [Program.evalInst, execInstWithSvc, branch, Bool.false_eq_true, ite_false, ite_true,
        Bool.not_true, Bool.not_false, bne_self_eq_false] <;>
      exact unchanged_memory rfl
  all_goals
    simp only [Program.evalInst, execInstWithSvc, execAddSubImm, execAddSubShift, execLogicalImm,
      execLogicalShift, execMoveWide, execBitfield, execDataProc2]
    first
    | exact unchanged_memory rfl
    | split <;> exact unchanged_memory rfl

theorem AtLocalInstruction.permitted {base : Address} {state : State} {instruction : Instr}
    (site : AtLocalInstruction base state instruction) : permitted instruction = true := by
  obtain ⟨index, valid, _, decodedAt⟩ := site
  have allowed := permitted_image ⟨index, valid⟩
  simpa [decodedAt] using allowed

end Snappy.UncompressBlock.ARM64
