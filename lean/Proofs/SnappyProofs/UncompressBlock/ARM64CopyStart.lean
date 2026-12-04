import SnappyProofs.UncompressBlock.ARM64CopyLoop

namespace Snappy.UncompressBlock.ARM64

open Arm64
open EthLib.Networking.Snappy

private def copyPointer : Instr := .addSubShift .W64 .SUB (.gpr 11) (.gpr 6) (.gpr 10) .LSL 0
private def copyWidthCompare : Instr := .addSubImm .W64 .SUBS .xzr (.gpr 10) 8 false
private def copyWidthBranch : Instr := .bCond .CC 28

private theorem start_decode :
    decoded 75 = some copyPointer ∧ decoded 76 = some copyWidthCompare ∧
      decoded 77 = some copyWidthBranch := by
  decide +kernel

private def copyPointerState (state : State) : State :=
  { state with
    regs := state.regs.write 11 (state.regs.regs 6#5 - state.regs.regs 10#5)
    pc := state.pc + 4 }

private def copyWidthState (state : State) : State :=
  { copyPointerState state with
    pstate := (AddWithCarry64 (state.regs.regs 10#5) (~~~8#64) true).2
    pc := state.pc + 8 }

def copyStartState (base : Address) (state : State) : State :=
  { copyWidthState state with
    pc := base + (if (state.regs.regs 10#5).toNat < 8 then 336#64 else 312#64) }

private theorem copy_pointer_effect (base : Address) (state : State) :
    (program base).evalInst copyPointer state = copyPointerState state := by
  simp [Program.evalInst, execInstWithSvc, copyPointer, copyPointerState, evalAddSub, subtract_word,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC, RegFile.read,
    shiftVal, shift64]

private theorem copy_width_effect (base : Address) (state : State) :
    (program base).evalInst copyWidthCompare (copyPointerState state) = copyWidthState state := by
  simp [Program.evalInst, execInstWithSvc, copyWidthCompare, copyWidthState, copyPointerState,
    evalAddSub, State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC,
    State.setPState, RegFile.read, RegFile.write, BitVec.add_assoc]

private theorem copy_branch_effect (base : Address) (state : State) (pc : state.pc = base + 300#64) :
    (program base).evalInst copyWidthBranch (copyWidthState state) = copyStartState base state := by
  have carryWord : (AddWithCarry64 (state.regs.regs 10#5) 18446744073709551607#64 true).2.c =
      decide (8 ≤ (state.regs.regs 10#5).toNat) := subtract_carry _ 8#64
  by_cases short : (state.regs.regs 10#5).toNat < 8 <;>
    simp [Program.evalInst, execInstWithSvc, copyWidthBranch, copyWidthState, copyStartState,
      ConditionHolds, State.setPC, State.advancePC, pc, short, carryWord, BitVec.add_assoc, Nat.not_le]

private theorem replay_copy_setup {base : Address} {state : State}
    (running : state.status = .Running) (loaded : ImageLoaded base state.mem) (pc : state.pc = base + 300#64) :
    ∃ trace, TracedSteps base 3 trace state (copyStartState base state) := by
  have pointer := TracedSteps.single (by decide : 75 < 95) start_decode.1 running loaded pc
  rw [copy_pointer_effect] at pointer
  let addressed := copyPointerState state
  have addressPC : addressed.pc = base + 304#64 := by
    change state.pc + 4#64 = _
    simp [pc, BitVec.add_assoc]
  have addressLive : addressed.status = .Running := running
  have addressLoaded : ImageLoaded base addressed.mem := loaded
  have compare := TracedSteps.single (by decide : 76 < 95) start_decode.2.1 addressLive addressLoaded addressPC
  rw [copy_width_effect] at compare
  let compared := copyWidthState state
  have comparedPC : compared.pc = base + 308#64 := by
    change state.pc + 8#64 = _
    simp [pc, BitVec.add_assoc]
  have comparedLive : compared.status = .Running := running
  have comparedLoaded : ImageLoaded base compared.mem := loaded
  have branch := TracedSteps.single (by decide : 77 < 95) start_decode.2.2 comparedLive comparedLoaded comparedPC
  rw [copy_branch_effect base state pc] at branch
  exact ⟨_, (pointer.append compare).append branch⟩

/-- Execute the data copy after the parser has accepted its offset and output
capacity. The offset selects a nonoverlapping wide copy or a byte copy. -/
theorem replay_copy_payload {initial current : State} {consumed offset remaining : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (payload : PayloadPosition initial current consumed produced)
    (offsetPositive : 0 < offset) (offsetFits : offset ≤ produced.size)
    (lengthFits : produced.size + remaining ≤ outputSize initial)
    (remainingWord : current.regs.regs 9#5 = BitVec.ofNat 64 remaining)
    (offsetWord : current.regs.regs 10#5 = BitVec.ofNat 64 offset)
    (pc : current.pc = initial.pc + 300#64) :
    ∃ final steps trace decoded, MetadataRun initial.pc steps trace [] current final ∧
      steps ≤ 6 * remaining + 6 ∧ final.pc = initial.pc + 20 ∧
      copyBytes produced offset remaining = .ok decoded ∧ PayloadPosition initial final consumed decoded := by
  have loaded := loaded_outside_output entry payload.outside
  obtain ⟨setupTrace, setup⟩ := replay_copy_setup payload.running loaded pc
  have offset64 : offset < 2 ^ 64 := by
    have bound := entry.outputExtent
    have h := payload.cursors.outputWithin
    omega
  let body := copyStartState initial.pc current
  have setup := setup.silent payload.running (by decide : 75 < 95) pc (by decide)
  have output : PayloadPosition initial body consumed produced := by
    refine ⟨⟨?_, ?_, payload.cursors.sourceWithin, payload.cursors.outputWithin⟩,
      payload.output, payload.initialized, payload.permissions, payload.outside, payload.running, ?_, ?_, ?_⟩
    · simpa [body, copyStartState, copyWidthState, copyPointerState, RegFile.write] using payload.cursors.source
    · simpa [body, copyStartState, copyWidthState, copyPointerState, RegFile.write] using payload.cursors.output
    · simpa [body, copyStartState, copyWidthState, copyPointerState, RegFile.write] using payload.sourceEnd
    · simpa [body, copyStartState, copyWidthState, copyPointerState, RegFile.write] using payload.outputStart
    · simpa [body, copyStartState, copyWidthState, copyPointerState, RegFile.write] using payload.outputEnd
  have sourceWord : body.regs.regs 11#5 =
      outputBase initial + BitVec.ofNat 64 (produced.size - offset) := by
    simp [body, copyStartState, copyWidthState, copyPointerState, RegFile.write,
      payload.cursors.output, offsetWord, BitVec.sub_eq_add_neg,
      BitVec.add_assoc]
    rw [← BitVec.sub_eq_add_neg, BitVec.ofNat_sub_ofNat_of_le _ _ offset64 offsetFits]
  have work : CopyWork initial body consumed produced offset remaining :=
    ⟨output, offsetPositive, offsetFits, lengthFits, by
      simpa [body, copyStartState, copyWidthState, copyPointerState, RegFile.write] using remainingWord,
      sourceWord⟩
  have totalOffset : (current.regs.regs 10#5).toNat = offset := by
    rw [offsetWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offset64]
  by_cases short : offset < 8
  · have atByte : body.pc = initial.pc + BitVec.ofNat 64 (4 * byteGuardIndex false) := by
      simp [body, copyStartState, totalOffset, short, byteGuardIndex]
    obtain ⟨final, steps, trace, decoded, executed, bound, nextTag, referenceCopy, result⟩ :=
      replay_complete_byte_copy entry remaining work atByte
    exact ⟨final, 3 + steps, setupTrace ++ trace, decoded, setup.append executed,
      by omega, nextTag, referenceCopy, result⟩
  · have atQword : body.pc = initial.pc + BitVec.ofNat 64 (4 * qwordGuardIndex false) := by
      simp [body, copyStartState, totalOffset, short, qwordGuardIndex]
    obtain ⟨final, steps, trace, decoded, executed, bound, nextTag, referenceCopy, result⟩ :=
      replay_complete_wide_copy entry remaining work (by omega) atQword
    exact ⟨final, 3 + steps, setupTrace ++ trace, decoded, setup.append executed,
      by omega, nextTag, referenceCopy, result⟩

end Snappy.UncompressBlock.ARM64
