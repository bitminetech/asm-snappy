import SnappyProofs.UncompressBlock.ARM64CopyDispatch

namespace Snappy.UncompressBlock.ARM64

open Arm64

inductive CopyFieldWidth where
  | one | two | four

def CopyFieldWidth.index : CopyFieldWidth → Nat
  | .one => 48
  | .two => 61
  | .four => 65

def CopyFieldWidth.bytes : CopyFieldWidth → Nat
  | .one => 1
  | .two => 2
  | .four => 4

def CopyFieldWidth.compare (width : CopyFieldWidth) : Instr :=
  match width with
  | .one => .addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 3) .LSL 0
  | .two | .four => .addSubImm .W64 .SUBS .xzr (.gpr 11) (BitVec.ofNat 12 width.bytes) false

def CopyFieldWidth.condition : CopyFieldWidth → CondCode
  | .one => .CS
  | .two | .four => .CC

def CopyFieldWidth.branch (width : CopyFieldWidth) : Instr :=
  .bCond width.condition (BitVec.ofNat 64 (4 * (93 - (width.index + 1))))

private theorem offset_bound_decode (width : CopyFieldWidth) :
    width.index < 95 ∧ width.index + 1 < 95 ∧
      decoded width.index = some width.compare ∧ decoded (width.index + 1) = some width.branch := by
  cases width <;> decide +kernel

private def CopyFieldWidth.flags (width : CopyFieldWidth) (state : State) : PState :=
  match width with
  | .one => (AddWithCarry64 (state.regs.regs 2#5) (~~~(state.regs.regs 3#5)) true).2
  | .two | .four => (AddWithCarry64 (state.regs.regs 11#5) (~~~(BitVec.ofNat 64 width.bytes)) true).2

def CopyFieldWidth.refuses (width : CopyFieldWidth) (state : State) : Bool :=
  match width with
  | .one => decide ((state.regs.regs 3#5).toNat ≤ (state.regs.regs 2#5).toNat)
  | .two | .four => decide ((state.regs.regs 11#5).toNat < width.bytes)

private theorem offset_bound_flag (width : CopyFieldWidth) (state : State) :
    ConditionHolds width.condition (width.flags state) = width.refuses state := by
  cases width
  · exact subtract_carry _ _
  all_goals
    unfold CopyFieldWidth.flags CopyFieldWidth.condition CopyFieldWidth.refuses ConditionHolds
    rw [subtract_carry]
    apply Bool.eq_iff_iff.mpr
    simp [CopyFieldWidth.bytes, Nat.not_le]
    exact ⟨decide_eq_true, of_decide_eq_true⟩

private def CopyFieldWidth.compared (width : CopyFieldWidth) (state : State) : State :=
  { state with pstate := width.flags state, pc := state.pc + 4 }

def CopyFieldWidth.checked (width : CopyFieldWidth) (base : Address) (state : State) : State :=
  { width.compared state with pc := base + BitVec.ofNat 64 (4 * (if width.refuses state then 93 else width.index + 2)) }

private theorem offset_bound_compare (width : CopyFieldWidth) (base : Address) (state : State) :
    (program base).evalInst width.compare state = width.compared state := by
  cases width <;>
    simp [Program.evalInst, execInstWithSvc, CopyFieldWidth.compare, CopyFieldWidth.compared,
      CopyFieldWidth.flags, CopyFieldWidth.bytes, evalAddSub, State.readReg, State.readReg64,
      State.writeReg, State.writeReg64, State.setPState, State.advancePC, RegFile.read,
      shiftVal, shift64]

private theorem offset_bound_branch (width : CopyFieldWidth) (base : Address) (state : State)
    (pc : state.pc = base + BitVec.ofNat 64 (4 * width.index)) :
    (program base).evalInst width.branch (width.compared state) = width.checked base state := by
  have flag := offset_bound_flag width state
  cases width <;>
    simp [Program.evalInst, execInstWithSvc, CopyFieldWidth.branch, CopyFieldWidth.compared,
      CopyFieldWidth.checked, CopyFieldWidth.index, State.setPC, State.advancePC, flag, pc,
      BitVec.add_assoc] <;> split <;> simp_all

/-- Check the required offset-field width before executing any corresponding
memory access. An incomplete field takes the corruption return directly. -/
theorem replay_copy_field_guard {base : Address} {state : State} (width : CopyFieldWidth)
    (running : state.status = .Running) (loaded : ImageLoaded base state.mem)
    (pc : state.pc = base + BitVec.ofNat 64 (4 * width.index)) :
    ∃ trace, TracedSteps base 2 trace state (width.checked base state) := by
  obtain ⟨compareInside, branchInside, compareDecoded, branchDecoded⟩ := offset_bound_decode width
  have compare := TracedSteps.single compareInside compareDecoded running loaded pc
  rw [offset_bound_compare] at compare
  let step := width.compared state
  have stepPC : step.pc = base + BitVec.ofNat 64 (4 * (width.index + 1)) := by
    change state.pc + 4#64 = _
    rw [pc]
    simp [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  have stepRunning : step.status = .Running := running
  have stepLoaded : ImageLoaded base step.mem := loaded
  have branch := TracedSteps.single branchInside branchDecoded stepRunning stepLoaded stepPC
  rw [offset_bound_branch width base state pc] at branch
  exact ⟨_, compare.append branch⟩

end Snappy.UncompressBlock.ARM64
