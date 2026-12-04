import SnappyProofs.UncompressBlock.ARM64Tag
import SnappyProofs.UncompressBlock.ARM64ElementStart

namespace Snappy.UncompressBlock.ARM64

open Arm64

private def literalShift : Instr := .bitfield .W32 .UBFM (.gpr 9) (.gpr 7) 2 31
private def literalCompare : Instr := .addSubImm .W32 .SUBS .xzr (.gpr 9) 60 false
private def literalLongBranch : Instr := .bCond .CS 12
private def literalShortLength : Instr := .addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false
private def literalSkipLong : Instr := .b 56

private theorem literal_header_decode :
    decoded 10 = some literalShift ∧ decoded 11 = some literalCompare ∧
      decoded 12 = some literalLongBranch ∧ decoded 13 = some literalShortLength ∧
      decoded 14 = some literalSkipLong := by
  decide +kernel

def literalUpper (state : State) : BitVec 32 := (state.regs.regs 7#5).truncate 32 >>> 2

private def afterLiteralShift (state : State) : State :=
  { state with
    regs := state.regs.write 9 ((literalUpper state).zeroExtend 64)
    pc := state.pc + 4 }

private def afterLiteralCompare (state : State) : State :=
  { afterLiteralShift state with
    pstate := (AddWithCarry32 (literalUpper state) (~~~60#32) true).2
    pc := state.pc + 8 }

def literalHeaderState (base : Address) (state : State) : State :=
  { afterLiteralCompare state with
    pc := base + (if 60 ≤ (literalUpper state).toNat then 60#64 else 52#64) }

private theorem literal_shift_effect (base : Address) (state : State) :
    (program base).evalInst literalShift state = afterLiteralShift state := by
  have sameOp : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
  simp [Program.evalInst, execInstWithSvc, literalShift, afterLiteralShift, literalUpper,
    evalBitfield, State.readReg, State.readReg32, State.readReg64, State.writeReg,
    State.writeReg64, State.advancePC, RegFile.read, sameOp]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

private theorem literal_compare_effect (base : Address) (state : State) :
    (program base).evalInst literalCompare (afterLiteralShift state) = afterLiteralCompare state := by
  simp [Program.evalInst, execInstWithSvc, literalCompare, afterLiteralShift, afterLiteralCompare,
    evalAddSub, State.readReg, State.readReg32, State.readReg64, State.writeReg,
    State.writeReg64, State.setPState, State.advancePC, RegFile.read, RegFile.write, BitVec.add_assoc]

private theorem literal_branch_effect (base : Address) (state : State) (pc : state.pc = base + 40#64) :
    (program base).evalInst literalLongBranch (afterLiteralCompare state) =
      literalHeaderState base state := by
  have carryWord : (AddWithCarry32 (literalUpper state) 4294967235#32 true).2.c =
      decide (60 ≤ (literalUpper state).toNat) := subtract_carry32 (literalUpper state) 60#32
  by_cases long : 60 ≤ (literalUpper state).toNat <;>
    simp [Program.evalInst, execInstWithSvc, literalLongBranch, afterLiteralCompare,
      literalHeaderState, ConditionHolds, carryWord, State.setPC, State.advancePC,
      pc, long, BitVec.add_assoc]

/-- The six high bits select an in-tag literal length or a following
little-endian length field. The decision reads only the tag. -/
theorem replay_literal_header {base : Address} {state : State} (running : state.status = .Running)
    (loaded : ImageLoaded base state.mem) (pc : state.pc = base + 40#64) :
    ∃ trace, TracedSteps base 3 trace state (literalHeaderState base state) := by
  let shifted := afterLiteralShift state
  let compared := afterLiteralCompare state
  have shiftPath := TracedSteps.single (by decide : 10 < 95) literal_header_decode.1 running loaded pc
  rw [literal_shift_effect] at shiftPath
  have shiftedPC : shifted.pc = base + 44#64 := by
    change state.pc + 4#64 = _
    simp [pc, BitVec.add_assoc]
  have shiftedRunning : shifted.status = .Running := running
  have shiftedLoaded : ImageLoaded base shifted.mem := loaded
  have comparePath := TracedSteps.single (by decide : 11 < 95) literal_header_decode.2.1
    shiftedRunning shiftedLoaded shiftedPC
  rw [literal_compare_effect] at comparePath
  have comparedPC : compared.pc = base + 48#64 := by
    change state.pc + 8#64 = _
    simp [pc, BitVec.add_assoc]
  have comparedRunning : compared.status = .Running := running
  have comparedLoaded : ImageLoaded base compared.mem := loaded
  have branchPath := TracedSteps.single (by decide : 12 < 95) literal_header_decode.2.2.1
    comparedRunning comparedLoaded comparedPC
  rw [literal_branch_effect base state pc] at branchPath
  exact ⟨_, (shiftPath.append comparePath).append branchPath⟩


private def shortLiteralLatch (base : Address) (state : State) : State :=
  let header := literalHeaderState base state
  { header with
    regs := header.regs.write 9 ((literalUpper state).zeroExtend 64 + 1)
    pc := header.pc + 4 }

def shortLiteralState (base : Address) (state : State) : State :=
  { shortLiteralLatch base state with pc := base + 112#64 }

private theorem short_length_effect (base : Address) (state : State) :
    (program base).evalInst literalShortLength (literalHeaderState base state) =
      shortLiteralLatch base state := by
  simp [Program.evalInst, execInstWithSvc, literalShortLength, literalHeaderState,
    shortLiteralLatch, afterLiteralCompare, afterLiteralShift, evalAddSub, add_word,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC,
    RegFile.read, RegFile.write]

private theorem skip_long_effect (base : Address) (state : State)
    (short : (literalUpper state).toNat < 60) :
    (program base).evalInst literalSkipLong (shortLiteralLatch base state) =
      shortLiteralState base state := by
  simp [Program.evalInst, execInstWithSvc, literalSkipLong, shortLiteralLatch, shortLiteralState,
    literalHeaderState, State.setPC, Nat.not_le.mpr short, BitVec.add_assoc]

/-- The short literal takes its positive length from the tag alone and
reaches the input/output length guards without accessing payload memory. -/
theorem replay_short_literal_length {base : Address} {state : State} (running : state.status = .Running)
    (loaded : ImageLoaded base state.mem) (pc : state.pc = base + 40#64)
    (short : (literalUpper state).toNat < 60) :
    ∃ trace, TracedSteps base 5 trace state (shortLiteralState base state) := by
  obtain ⟨_, header⟩ := replay_literal_header running loaded pc
  let current := literalHeaderState base state
  let latch := shortLiteralLatch base state
  have currentRunning : current.status = .Running := running
  have currentLoaded : ImageLoaded base current.mem := loaded
  have currentPC : current.pc = base + 52#64 := by
    simp [current, literalHeaderState, Nat.not_le.mpr short]
  have setLength := TracedSteps.single (by decide : 13 < 95) literal_header_decode.2.2.2.1
    currentRunning currentLoaded currentPC
  rw [short_length_effect] at setLength
  have latchRunning : latch.status = .Running := running
  have latchLoaded : ImageLoaded base latch.mem := loaded
  have latchPC : latch.pc = base + 56#64 := by
    change current.pc + 4#64 = _
    simp [currentPC, BitVec.add_assoc]
  have jump := TracedSteps.single (by decide : 14 < 95) literal_header_decode.2.2.2.2
    latchRunning latchLoaded latchPC
  rw [skip_long_effect base state short] at jump
  exact ⟨_, (header.append setLength).append jump⟩


theorem literal_upper_nat {state : State} {tag : BitVec 8}
    (word : state.regs.regs 7#5 = tag.zeroExtend 64) :
    (literalUpper state).toNat = tag.toNat / 4 := by
  have small : tag.toNat < 2 ^ 32 := Nat.lt_trans tag.isLt (by decide)
  rw [literalUpper, word]
  simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt small]

/-- The actual short-header instructions preserve the input/output coordinates
while delivering the decoded short length to the common capacity checks. -/
theorem replay_short_header {initial current : State} {consumed : Nat} {produced : ByteArray}
    {tag : BitVec 8} (entry : CallEntry initial)
    (position : PayloadPosition initial current consumed produced)
    (pc : current.pc = initial.pc + 40#64)
    (word : current.regs.regs 7#5 = tag.zeroExtend 64) (short : tag.toNat / 4 < 60) :
    ∃ next trace, TracedSteps initial.pc 5 trace current next ∧
      PayloadPosition initial next consumed produced ∧ next.pc = initial.pc + 112#64 ∧
      (next.regs.regs 9#5).toNat = tag.toNat / 4 + 1 := by
  let next := shortLiteralState initial.pc current
  obtain ⟨trace, ran⟩ := replay_short_literal_length position.running
    (loaded_outside_output entry position.outside) pc (by rw [literal_upper_nat word]; exact short)
  refine ⟨next, trace, ran, position.readonlyAdvance position.cursors.sourceWithin
    ?_ rfl position.running ?_, rfl, ?_⟩
  · have coordinate : next.regs.regs 2#5 = current.regs.regs 2#5 := by rfl
    rw [coordinate]
    exact position.cursors.source
  · intro index coordinate
    rcases coordinate with h | h | h | h <;> subst index <;> rfl
  · change (((literalUpper current).zeroExtend 64) + 1#64).toNat = _
    have small : tag.toNat / 4 + 1 < 2 ^ 64 := by have := tag.isLt; omega
    simp [BitVec.toNat_add,
      BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), literal_upper_nat word, Nat.mod_eq_of_lt small]

/-- The long header leaves the stream cursors unchanged and deposits the
upper six tag bits in the same length register used by the metadata guard. -/
theorem replay_long_header {initial current : State} {consumed : Nat} {produced : ByteArray}
    {tag : BitVec 8} (entry : CallEntry initial)
    (position : PayloadPosition initial current consumed produced)
    (pc : current.pc = initial.pc + 40#64)
    (word : current.regs.regs 7#5 = tag.zeroExtend 64) (long : 60 ≤ tag.toNat / 4) :
    ∃ next trace, TracedSteps initial.pc 3 trace current next ∧
      PayloadPosition initial next consumed produced ∧ next.pc = initial.pc + 60#64 ∧
      (next.regs.regs 9#5).toNat = tag.toNat / 4 := by
  let next := literalHeaderState initial.pc current
  obtain ⟨trace, ran⟩ := replay_literal_header position.running
    (loaded_outside_output entry position.outside) pc
  have selectsLong : 60 ≤ (literalUpper current).toNat := by rwa [literal_upper_nat word]
  refine ⟨next, trace, ran, position.readonlyAdvance position.cursors.sourceWithin
    ?_ rfl position.running ?_, ?_, ?_⟩
  · have coordinate : next.regs.regs 2#5 = current.regs.regs 2#5 := by rfl
    rw [coordinate]
    exact position.cursors.source
  · intro index coordinate
    rcases coordinate with h | h | h | h <;> subst index <;> rfl
  · simp [next, literalHeaderState, selectsLong]
  · change ((literalUpper current).zeroExtend 64).toNat = _
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64),
      literal_upper_nat word]

end Snappy.UncompressBlock.ARM64
