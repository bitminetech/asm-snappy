import SnappyProofs.UncompressBlock.ARM64Invariant
import SnappyProofs.UncompressBlock.ARM64Arithmetic

namespace Snappy.UncompressBlock.ARM64

open Arm64

/-- The outer loop either finds another input tag or reaches the length check.
The length check then selects the success or corruption return. -/
inductive Guard where
  | inputExhausted
  | outputIncomplete

def Guard.index : Guard → Nat
  | .inputExhausted => 5
  | .outputIncomplete => 89

def Guard.left : Guard → BitVec 5
  | .inputExhausted => 2
  | .outputIncomplete => 6

def Guard.right : Guard → BitVec 5
  | .inputExhausted => 3
  | .outputIncomplete => 5

def Guard.condition : Guard → CondCode
  | .inputExhausted => .CS
  | .outputIncomplete => .NE

def Guard.target : Guard → Nat
  | .inputExhausted => 89
  | .outputIncomplete => 93

def Guard.compare (guard : Guard) : Instr :=
    .addSubShift .W64 .SUBS .xzr (.gpr guard.left) (.gpr guard.right) .LSL 0

def Guard.branch (guard : Guard) : Instr :=
  .bCond guard.condition (BitVec.ofNat 64 (4 * (guard.target - (guard.index + 1))))

private theorem guard_decode (guard : Guard) :
    guard.index < 95 ∧ guard.index + 1 < 95 ∧
      decoded guard.index = some guard.compare ∧ decoded (guard.index + 1) = some guard.branch := by
  cases guard <;> decide +kernel

def Guard.taken (guard : Guard) (state : State) : Bool :=
  let left := state.regs.regs guard.left
  let right := state.regs.regs guard.right
  match guard with
  | .inputExhausted => decide (right.toNat ≤ left.toNat)
  | .outputIncomplete => !(left == right)

def Guard.destination (guard : Guard) (initial : State) : Nat :=
  if guard.taken initial then guard.target else guard.index + 2

def Guard.afterCompare (guard : Guard) (current : State) : State :=
  { current with pc := current.pc + 4,
                 pstate := (AddWithCarry64 (current.regs.regs guard.left)
                   (~~~(current.regs.regs guard.right)) true).2 }

def Guard.after (guard : Guard) (base : Address) (current : State) : State :=
  { guard.afterCompare current with pc := base + BitVec.ofNat 64 (4 * guard.destination current) }

private theorem guard_compare_effect (guard : Guard) (base : Address) (current : State) :
    (program base).evalInst guard.compare current = guard.afterCompare current := by
  cases guard <;>
    simp [Program.evalInst, execInstWithSvc, Guard.compare, Guard.afterCompare, Guard.left, Guard.right,
      evalAddSub, shiftVal, shift64, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
      State.setPState, State.advancePC, RegFile.read]

private theorem guard_pc (guard : Guard) (base : Address) :
    base + BitVec.ofNat 64 (4 * guard.index) + 4#64 =
      base + BitVec.ofNat 64 (4 * (guard.index + 1)) := by
  cases guard <;> simp [Guard.index, BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
private theorem guard_branch_effect (guard : Guard) (base : Address) (current : State)
    (pc : current.pc = base + BitVec.ofNat 64 (4 * guard.index)) :
    (program base).evalInst guard.branch (guard.afterCompare current) = guard.after base current := by
  cases guard <;>
    simp [Program.evalInst, execInstWithSvc, Guard.branch, Guard.index, Guard.target, Guard.condition,
      Guard.afterCompare, Guard.after, Guard.destination, Guard.taken, Guard.left, Guard.right,
      ConditionHolds, subtract_zero, subtract_carry, State.setPC, State.advancePC, pc,
      BitVec.add_assoc] <;> split <;> simp_all
  have notTaken : ¬ (current.regs.regs 3#5).toNat ≤ (current.regs.regs 2#5).toNat := by omega
  simp [notTaken]

theorem replay_guard {base : Address} {current : State} (guard : Guard)
    (running : current.status = .Running) (loaded : ImageLoaded base current.mem)
    (pc : current.pc = base + BitVec.ofNat 64 (4 * guard.index)) :
    ∃ trace, TracedSteps base 2 trace current (guard.after base current) := by
  obtain ⟨cmpInside, branchInside, cmpDecoded, branchDecoded⟩ := guard_decode guard
  let mid := guard.afterCompare current
  have compareFetch : (program base).fetchMem current.mem current.pc = some guard.compare := by
    rw [pc, fetch_word loaded cmpInside, cmpDecoded]
  have midPC : mid.pc = base + BitVec.ofNat 64 (4 * (guard.index + 1)) := by
    change current.pc + 4#64 = _
    rw [pc, guard_pc]
  have branchFetch : (program base).fetchMem mid.mem mid.pc = some guard.branch := by
    have image : ImageLoaded base mid.mem := loaded
    rw [midPC, fetch_word image branchInside, branchDecoded]
  have tail : TracedSteps base 1 (instructionAccess mid guard.branch ++ []) mid
      (guard.after base current) := by
    rw [← guard_branch_effect guard base current pc]
    exact .step ⟨guard.index + 1, branchInside, midPC, branchDecoded⟩ running branchFetch (.done _)
  refine ⟨instructionAccess current guard.compare ++ (instructionAccess mid guard.branch ++ []),
    .step ⟨guard.index, cmpInside, pc, cmpDecoded⟩ running compareFetch ?_⟩
  rw [guard_compare_effect]
  exact tail

end Snappy.UncompressBlock.ARM64
