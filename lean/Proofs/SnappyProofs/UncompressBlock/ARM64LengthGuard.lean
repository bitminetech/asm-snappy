import SnappyProofs.UncompressBlock.ARM64Replay
import SnappyProofs.UncompressBlock.ARM64Arithmetic

namespace Snappy.UncompressBlock.ARM64

open Arm64

/-- Each guarded transfer first subtracts the cursor from its range end and
refuses before entering the transfer loop if the requested length is larger. -/
inductive LengthGuard where
  | literalExtra | literalInput | literalOutput | copyOffset | copyOutput

def LengthGuard.index : LengthGuard → Nat
  | .literalExtra => 16
  | .literalInput => 28
  | .literalOutput => 31
  | .copyOffset => 69
  | .copyOutput => 72

def LengthGuard.ending : LengthGuard → BitVec 5
  | .literalExtra | .literalInput => 3
  | .literalOutput | .copyOutput => 5
  | .copyOffset => 6

def LengthGuard.cursor : LengthGuard → BitVec 5
  | .literalExtra | .literalInput => 2
  | .literalOutput | .copyOutput => 6
  | .copyOffset => 4

def LengthGuard.subtract (guard : LengthGuard) : Instr :=
  .addSubShift .W64 .SUB (.gpr 11) (.gpr guard.ending) (.gpr guard.cursor) .LSL 0

def LengthGuard.requested : LengthGuard → BitVec 5
  | .literalExtra | .copyOffset => 10
  | .literalInput | .literalOutput | .copyOutput => 9

def LengthGuard.compare (guard : LengthGuard) : Instr :=
  match guard with
  | .literalExtra => .addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 10) .LSL 0
  | _ => .addSubShift .W64 .SUBS .xzr (.gpr guard.requested) (.gpr 11) .LSL 0

def LengthGuard.condition : LengthGuard → CondCode
  | .literalExtra => .CC
  | _ => .HI

def LengthGuard.branch (guard : LengthGuard) : Instr :=
  .bCond guard.condition (BitVec.ofNat 64 (4 * (93 - (guard.index + 2))))

private theorem length_guard_decode (guard : LengthGuard) :
    guard.index < 95 ∧ guard.index + 1 < 95 ∧ guard.index + 2 < 95 ∧
      decoded guard.index = some guard.subtract ∧
      decoded (guard.index + 1) = some guard.compare ∧
      decoded (guard.index + 2) = some guard.branch := by
  cases guard <;> decide +kernel

def LengthGuard.remaining (guard : LengthGuard) (state : State) : Address :=
  state.regs.regs guard.ending - state.regs.regs guard.cursor

private def LengthGuard.flags (guard : LengthGuard) (state : State) : PState :=
  let request := state.regs.regs guard.requested
  let remaining := guard.remaining state
  match guard with
  | .literalExtra => (AddWithCarry64 remaining (~~~request) true).2
  | _ => (AddWithCarry64 request (~~~remaining) true).2

def LengthGuard.refused (guard : LengthGuard) (state : State) : Bool :=
  ConditionHolds guard.condition (guard.flags state)

private theorem hi_compare (request remaining : Address) :
    ConditionHolds .HI (AddWithCarry64 request (~~~remaining) true).2 = true ↔
      remaining.toNat < request.toNat := by
  unfold ConditionHolds
  rw [subtract_carry, subtract_zero]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨greater, different⟩
    by_cases strict : remaining.toNat < request.toNat
    · exact strict
    · have same : request.toNat = remaining.toNat := by omega
      have word := BitVec.eq_of_toNat_eq same
      simp [word] at different
  · intro strict
    refine ⟨by omega, ?_⟩
    have word : request ≠ remaining := by
      intro equal
      rw [equal] at strict
      omega
    simp [word]

theorem LengthGuard.refused_iff (guard : LengthGuard) (state : State) :
    guard.refused state = true ↔ (guard.remaining state).toNat < (state.regs.regs guard.requested).toNat := by
  cases guard
  case literalExtra =>
    simp [LengthGuard.refused, LengthGuard.condition, LengthGuard.flags, ConditionHolds,
      subtract_carry, Nat.not_le]
  all_goals exact hi_compare _ _

private def LengthGuard.afterSubtract (guard : LengthGuard) (state : State) : State :=
  { state with regs := state.regs.write 11 (guard.remaining state), pc := state.pc + 4 }

private def LengthGuard.afterCompare (guard : LengthGuard) (state : State) : State :=
  { guard.afterSubtract state with pstate := guard.flags state, pc := state.pc + 8 }

def LengthGuard.after (guard : LengthGuard) (base : Address) (state : State) : State :=
  { guard.afterCompare state with
    pc := base + BitVec.ofNat 64 (4 * (if guard.refused state then 93 else guard.index + 3)) }

private theorem length_subtract_effect (guard : LengthGuard) (base : Address) (state : State) :
    (program base).evalInst guard.subtract state = guard.afterSubtract state := by
  cases guard <;>
    simp [Program.evalInst, execInstWithSvc, LengthGuard.subtract, LengthGuard.remaining,
      LengthGuard.afterSubtract, LengthGuard.ending, LengthGuard.cursor, evalAddSub, subtract_word,
      State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC, RegFile.read,
      shiftVal, shift64]

private theorem length_compare_effect (guard : LengthGuard) (base : Address) (state : State) :
    (program base).evalInst guard.compare (guard.afterSubtract state) = guard.afterCompare state := by
  cases guard <;>
    simp [Program.evalInst, execInstWithSvc, LengthGuard.compare, LengthGuard.afterSubtract,
      LengthGuard.requested,
    LengthGuard.afterCompare, LengthGuard.flags, evalAddSub, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.setPState, State.advancePC, RegFile.read, RegFile.write,
    shiftVal, shift64, BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
private theorem length_branch_effect (guard : LengthGuard) (base : Address) (state : State)
    (pc : state.pc = base + BitVec.ofNat 64 (4 * guard.index)) :
    (program base).evalInst guard.branch (guard.afterCompare state) = guard.after base state := by
  cases guard <;>
    simp [Program.evalInst, execInstWithSvc, LengthGuard.branch, LengthGuard.after, LengthGuard.afterCompare,
      LengthGuard.refused, LengthGuard.index, State.setPC, State.advancePC, pc, BitVec.add_assoc] <;>
    split <;> simp_all

theorem replay_length_guard {base : Address} {state : State} (guard : LengthGuard)
    (running : state.status = .Running) (loaded : ImageLoaded base state.mem)
    (pc : state.pc = base + BitVec.ofNat 64 (4 * guard.index)) :
    ∃ trace, TracedSteps base 3 trace state (guard.after base state) := by
  obtain ⟨subInside, cmpInside, branchInside, subDecoded, cmpDecoded, branchDecoded⟩ := length_guard_decode guard
  have subtractPath := TracedSteps.single subInside subDecoded running loaded pc
  rw [length_subtract_effect] at subtractPath
  let subtracted := guard.afterSubtract state
  let compared := guard.afterCompare state
  have subtractedPC : subtracted.pc = base + BitVec.ofNat 64 (4 * (guard.index + 1)) := by
    change state.pc + 4#64 = _
    rw [pc]
    simp [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  have subtractedRunning : subtracted.status = .Running := running
  have subtractedLoaded : ImageLoaded base subtracted.mem := loaded
  have comparePath := TracedSteps.single cmpInside cmpDecoded subtractedRunning subtractedLoaded subtractedPC
  rw [length_compare_effect] at comparePath
  have comparedPC : compared.pc = base + BitVec.ofNat 64 (4 * (guard.index + 2)) := by
    change state.pc + 8#64 = _
    rw [pc]
    simp [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  have comparedRunning : compared.status = .Running := running
  have comparedLoaded : ImageLoaded base compared.mem := loaded
  have branchPath := TracedSteps.single branchInside branchDecoded comparedRunning comparedLoaded comparedPC
  rw [length_branch_effect guard base state pc] at branchPath
  exact ⟨_, (subtractPath.append comparePath).append branchPath⟩


theorem LengthGuard.keeps_reg (guard : LengthGuard) (base : Address) (state : State)
    (index : BitVec 5) (other : index ≠ 11#5) :
    (guard.after base state).regs.regs index = state.regs.regs index := by
  simp [LengthGuard.after, LengthGuard.afterCompare, LengthGuard.afterSubtract, RegFile.write, other]

end Snappy.UncompressBlock.ARM64
