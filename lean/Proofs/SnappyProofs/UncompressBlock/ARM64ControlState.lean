import SnappyProofs.UncompressBlock.ARM64Control
import SnappyProofs.UncompressBlock.ARM64Authorization

namespace Snappy.UncompressBlock.ARM64

open Arm64

structure SameControl (site : Nat) (left right : State) : Prop where
  pc : left.pc = right.pc
  flags : left.pstate = right.pstate
  read : ∀ register, controlLive site register = true → left.readReg64 register = right.readReg64 register

def RegistersAgree (left right : State) (registers : List Reg) : Prop :=
  ∀ register ∈ registers, left.readReg64 register = right.readReg64 register

theorem SameControl.inputs {site : Nat} {left right : State} {instruction : Instr}
    (same : SameControl site left right) (inside : site < 95) (code : decoded site = some instruction) :
    RegistersAgree left right (controlInputs instruction) :=
  fun register occurrence => same.read register (image_control_inputs inside code register occurrence)

theorem read_width_eq {left right : State} {register : Reg}
    (same : left.readReg64 register = right.readReg64 register) (width : Width) :
    left.readReg width register = right.readReg width register := by
  cases width <;> simp [State.readReg, State.readReg32, same]

private theorem read_after_write {state : State} {register written : Reg} (value : Address)
    (different : register ≠ written) :
    (state.writeReg64 written value).readReg64 register = state.readReg64 register := by
  cases register <;> cases written <;>
    simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write] at different ⊢
  rename_i readIndex writeIndex
  by_cases reserve : writeIndex = 31#5
  · simp [reserve]
  · simp [reserve, different]

private theorem read_written_override {left right : State} {register : Reg} (leftValue rightValue : Address)
    (write : leftValue = rightValue) :
    (left.writeReg64 register leftValue).readReg64 register =
      (right.writeReg64 register rightValue).readReg64 register := by
  cases register <;>
    simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, write]
  split <;> simp

/-- Agreement after a known destination is updated. The old contents of that
destination are immaterial; all other registers keep their previous relation. -/
theorem write_reg_agrees {left right : State} {register written : Reg} {leftValue rightValue : Address}
    (newValue : register = written → leftValue = rightValue)
    (oldValues : register ≠ written → left.readReg64 register = right.readReg64 register) :
    (left.writeReg64 written leftValue).readReg64 register =
      (right.writeReg64 written rightValue).readReg64 register := by
  by_cases equal : register = written
  · subst register
    exact read_written_override leftValue rightValue (newValue rfl)
  · rw [read_after_write _ equal, read_after_write _ equal]
    exact oldValues equal

theorem operand_write_agrees {left right : State} {register written : Reg}
    {leftValue rightValue : Address} (width : Width)
    (newValue : register = written → leftValue = rightValue)
    (oldValues : register ≠ written → left.readReg64 register = right.readReg64 register) :
    (left.writeReg width written leftValue).readReg64 register =
      (right.writeReg width written rightValue).readReg64 register := by
  apply write_reg_agrees
  · intro equal
    rw [newValue equal]
  · exact oldValues

theorem address_values (left right : State) (addr : AddrMode)
    (same : RegistersAgree left right (addressRegs addr)) :
    evalAddrMode left addr = evalAddrMode right addr := by
  cases addr <;> simp [addressRegs, RegistersAgree] at same
  all_goals simp [evalAddrMode, same]

theorem SameControl.accesses {site : Nat} {left right : State} {instruction : Instr}
    (same : SameControl site left right) (inside : site < 95) (code : decoded site = some instruction) :
    instructionAccess left instruction = instructionAccess right instruction := by
  have inputs := same.inputs inside code
  cases instruction <;> try simp [instructionAccess, same.pc]
  case ldp w signed first second address =>
    rw [address_values left right address inputs]
  case ldr w size signed dst address =>
    rw [address_values left right address inputs]
  case str size src address =>
    rw [address_values left right address inputs]

end Snappy.UncompressBlock.ARM64
