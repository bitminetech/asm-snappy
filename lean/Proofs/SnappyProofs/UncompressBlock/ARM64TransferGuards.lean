import SnappyProofs.UncompressBlock.ARM64LoopTransfer

namespace Snappy.UncompressBlock.ARM64

open Arm64

private def qwordCompare : Instr := .addSubImm .W64 .SUBS .xzr (.gpr 9) 8 false
private def qwordBranch : Instr := .bCond .CC 20

def qwordGuardIndex (literal : Bool) : Nat := if literal then 34 else 78
def byteGuardIndex (literal : Bool) : Nat := if literal then 40 else 84

private theorem qword_decode (literal : Bool) :
    qwordGuardIndex literal < 95 ∧ qwordGuardIndex literal + 1 < 95 ∧
      decoded (qwordGuardIndex literal) = some qwordCompare ∧
      decoded (qwordGuardIndex literal + 1) = some qwordBranch := by
  cases literal <;> decide +kernel

private def afterQwordCompare (state : State) : State :=
  { state with
    pstate := (AddWithCarry64 (state.regs.regs 9#5) (~~~8#64) true).2
    pc := state.pc + 4 }

def afterQwordGuard (literal : Bool) (base : Address) (state : State) : State :=
  { afterQwordCompare state with
    pc := base + BitVec.ofNat 64
      (4 * if (state.regs.regs 9#5).toNat < 8 then byteGuardIndex literal else qwordGuardIndex literal + 2) }

private theorem qword_compare_effect (base : Address) (state : State) :
    (program base).evalInst qwordCompare state = afterQwordCompare state := by
  simp [Program.evalInst, execInstWithSvc, qwordCompare, afterQwordCompare, evalAddSub,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64,
    State.setPState, State.advancePC, RegFile.read]

set_option linter.unusedSimpArgs false in
private theorem qword_branch_effect (literal : Bool) (base : Address) (state : State)
    (pc : state.pc = base + BitVec.ofNat 64 (4 * qwordGuardIndex literal)) :
    (program base).evalInst qwordBranch (afterQwordCompare state) =
      afterQwordGuard literal base state := by
  have carryWord : (AddWithCarry64 (state.regs.regs 9#5) 18446744073709551607#64 true).2.c =
      decide (8 ≤ (state.regs.regs 9#5).toNat) := subtract_carry _ 8#64
  cases literal <;> by_cases short : (state.regs.regs 9#5).toNat < 8 <;>
    simp [Program.evalInst, execInstWithSvc, qwordBranch, afterQwordCompare, afterQwordGuard,
      qwordGuardIndex, byteGuardIndex, ConditionHolds, State.setPC, State.advancePC,
      pc, short, carryWord, BitVec.add_assoc, Nat.not_le, Nat.not_lt]

/-- The wide loop reads or writes eight bytes only when its remaining count
can accommodate the transfer. Otherwise it hands off to the byte loop. -/
theorem replay_qword_guard {base : Address} {state : State} (literal : Bool)
    (running : state.status = .Running) (loaded : ImageLoaded base state.mem)
    (pc : state.pc = base + BitVec.ofNat 64 (4 * qwordGuardIndex literal)) :
    ∃ trace, TracedSteps base 2 trace state (afterQwordGuard literal base state) := by
  obtain ⟨compareInside, branchInside, compareDecoded, branchDecoded⟩ := qword_decode literal
  have comparePath := TracedSteps.single compareInside compareDecoded running loaded pc
  rw [qword_compare_effect] at comparePath
  let compared := afterQwordCompare state
  have comparedPC : compared.pc = base + BitVec.ofNat 64 (4 * (qwordGuardIndex literal + 1)) := by
    change state.pc + 4#64 = _
    rw [pc]
    simp [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  have comparedRunning : compared.status = .Running := running
  have comparedLoaded : ImageLoaded base compared.mem := loaded
  have branchPath := TracedSteps.single branchInside branchDecoded comparedRunning comparedLoaded comparedPC
  rw [qword_branch_effect literal base state pc] at branchPath
  exact ⟨_, comparePath.append branchPath⟩

private def byteTest (literal : Bool) : Instr :=
  .cbz .W64 false (.gpr 9) (if literal then 20 else -316)

private theorem byte_guard_decode (literal : Bool) :
    byteGuardIndex literal < 95 ∧ decoded (byteGuardIndex literal) = some (byteTest literal) := by
  cases literal <;> decide +kernel

def afterByteGuard (literal : Bool) (base : Address) (state : State) : State :=
  { state with
    pc := base + BitVec.ofNat 64 (4 * if state.regs.regs 9#5 = 0#64 then
      (if literal then 45 else 5) else byteGuardIndex literal + 1) }

private theorem byte_guard_effect (literal : Bool) (base : Address) (state : State)
    (pc : state.pc = base + BitVec.ofNat 64 (4 * byteGuardIndex literal)) :
    (program base).evalInst (byteTest literal) state = afterByteGuard literal base state := by
  cases literal <;> by_cases exhausted : state.regs.regs 9#5 = 0#64 <;>
    simp [Program.evalInst, execInstWithSvc, byteTest, afterByteGuard, byteGuardIndex,
      State.readReg, State.readReg64, RegFile.read, State.setPC, State.advancePC, pc, exhausted,
      BitVec.add_assoc]

/-- The byte loop exits without a memory operation when no bytes remain. -/
theorem replay_byte_guard {base : Address} {state : State} (literal : Bool)
    (running : state.status = .Running) (loaded : ImageLoaded base state.mem)
    (pc : state.pc = base + BitVec.ofNat 64 (4 * byteGuardIndex literal)) :
    ∃ trace, TracedSteps base 1 trace state (afterByteGuard literal base state) := by
  obtain ⟨inside, decoded⟩ := byte_guard_decode literal
  have path := TracedSteps.single inside decoded running loaded pc
  rw [byte_guard_effect literal base state pc] at path
  exact ⟨_, path⟩

end Snappy.UncompressBlock.ARM64
