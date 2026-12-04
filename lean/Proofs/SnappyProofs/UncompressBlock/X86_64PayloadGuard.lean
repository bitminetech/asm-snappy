import SnappyProofs.UncompressBlock.X86_64Payload

namespace Snappy.UncompressBlock.X86_64

open X86

def PayloadMove.guardPC : PayloadMove → Nat
  | .literalWord => 136
  | .literalByte => 162
  | .copyWord => 319
  | .copyByte => 345

def PayloadMove.guardTarget : PayloadMove → Nat
  | .literalWord => 162
  | .literalByte => 184
  | .copyWord => 345
  | .copyByte => 23

def PayloadMove.checkLength (move : PayloadMove) : Instr :=
  if move.size = .q then ⟨.bin .cmp .q (.reg .rdi) (.imm 8), 4⟩
  else ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩

def PayloadMove.guardBranch : PayloadMove → Instr
  | .literalWord | .copyWord => ⟨.jcc .b 20, 2⟩
  | .literalByte => ⟨.jcc .e 17, 2⟩
  | .copyByte => ⟨.jcc .e (-331), 6⟩

private theorem guard_branch_shape (move : PayloadMove) :
    move.guardBranch =
      ⟨.jcc (if move.size = .q then .b else .e)
        (BitVec.ofNat 64 move.guardTarget - BitVec.ofNat 64 move.readPC), move.guardBranch.len⟩ := by
  cases move <;> decide

def PayloadMove.skip (move : PayloadMove) (state : Cpu) : Prop :=
  if move.size = .q then state.regs.rdi.toNat < 8 else state.regs.rdi = 0#64

instance (move : PayloadMove) (state : Cpu) : Decidable (move.skip state) := by
  unfold PayloadMove.skip
  split <;> infer_instance

private theorem guardEncodings (move : PayloadMove) :
    AtEncoding move.guardPC move.checkLength ∧
      AtEncoding (move.guardPC + move.checkLength.len) move.guardBranch := by
  cases move <;> decide +kernel

private theorem guard_fallthrough (move : PayloadMove) :
    BitVec.ofNat 64 (move.guardPC + move.checkLength.len) + BitVec.ofNat 64 move.guardBranch.len =
      BitVec.ofNat 64 move.readPC := by
  cases move <;> decide

private theorem guard_target (move : PayloadMove) : move.guardTarget < 385 := by
  cases move <;> decide

set_option linter.unusedSimpArgs false in
private theorem compare_eight (state : Cpu) (running : state.ms = none) :
    step ⟨.bin .cmp .q (.reg .rdi) (.imm 8), 4⟩ state =
      { state with flags := Flags.sub .q state.regs.rdi 8 state.flags
                   rip := state.rip + 4 } := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, Operand.isMem, wellFormed2,
    Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Value.trunc_q, Regs.get]

set_option linter.unusedSimpArgs false in
private theorem test_zero (state : Cpu) (running : state.ms = none) :
    let next := step ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩ state
    next.flags.zf = decide (state.regs.rdi = 0#64) ∧ next.rip = state.rip + 3 ∧
      next.regs = state.regs ∧ next.mem = state.mem ∧ next.ms = none := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, Operand.isMem, wellFormed2, Cpu.readOperand,
    Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.get, Flags.logic, Flags.fromResult,
    Value.isZero, Value.trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp

private theorem test_length (move : PayloadMove) (state : Cpu) (running : state.ms = none) :
    let next := step move.checkLength state
    (if move.size = .q then Cc.b else Cc.e).eval next.flags = decide (move.skip state) ∧
      next.rip = state.rip + BitVec.ofNat 64 move.checkLength.len ∧ next.regs = state.regs ∧
      next.mem = state.mem ∧ next.ms = none := by
  have word :
      let next := step ⟨.bin .cmp .q (.reg .rdi) (.imm 8), 4⟩ state
      next.flags.cf = decide (state.regs.rdi.toNat < 8) ∧ next.rip = state.rip + 4 ∧
        next.regs = state.regs ∧ next.mem = state.mem ∧ next.ms = none := by
    rw [compare_eight state running]
    exact ⟨compare_q_borrow _ _ _, rfl, rfl, rfl, running⟩
  cases move
  · exact test_zero state running
  · exact word
  · exact test_zero state running
  · exact word

theorem replay_payload_guard {initial : CallState} {current : Cpu} (move : PayloadMove)
    (entry : CallEntry initial) (loaded : ImageLoaded initial.cpu.rip current.mem)
    (running : current.ms = none) (atGuard : current.rip = initial.cpu.rip + BitVec.ofNat 64 move.guardPC) :
    ∃ final trace, trace.length = 2 ∧ Traced initial.cpu.rip trace current final ∧ ReadFree trace ∧
      final.rip = initial.cpu.rip + BitVec.ofNat 64 (if move.skip current then move.guardTarget else move.readPC) ∧
      final.regs = current.regs ∧ final.mem = current.mem ∧ final.ms = none := by
  let tested := step move.checkLength current
  let condition := if move.size = .q then Cc.b else Cc.e
  let displacement := BitVec.ofNat 64 move.guardTarget - BitVec.ofNat 64 move.readPC
  have test := test_length move current running
  change condition.eval tested.flags = _ ∧ tested.rip = _ ∧ tested.regs = _ ∧ tested.mem = _ ∧
    tested.ms = _ at test
  have testedPC : tested.rip = initial.cpu.rip + BitVec.ofNat 64 (move.guardPC + move.checkLength.len) := by
    rw [test.2.1, atGuard, BitVec.add_assoc, ← BitVec.ofNat_add]
  have fallthrough : tested.rip + BitVec.ofNat 64 move.guardBranch.len =
      initial.cpu.rip + BitVec.ofNat 64 move.readPC := by
    rw [testedPC, BitVec.add_assoc, guard_fallthrough]
  have target : tested.rip + BitVec.ofNat 64 move.guardBranch.len + displacement =
      initial.cpu.rip + BitVec.ofNat 64 move.guardTarget := by
    rw [fallthrough, BitVec.add_assoc]
    change initial.cpu.rip +
      (BitVec.ofNat 64 move.readPC + (BitVec.ofNat 64 move.guardTarget - BitVec.ofNat 64 move.readPC)) = _
    rw [BitVec.add_comm (BitVec.ofNat 64 move.readPC), BitVec.sub_add_cancel]
  have targetValid : canonical (tested.rip + BitVec.ofNat 64 move.guardBranch.len + displacement) = true := by
    rw [target]
    exact code_address entry (guard_target move)
  let final := step move.guardBranch tested
  have effect := branch tested condition displacement move.guardBranch.len test.2.2.2.2 targetValid
  have exactBranch : final = step ⟨.jcc condition displacement, move.guardBranch.len⟩ tested := by
    exact congrArg (fun instruction => step instruction tested) (guard_branch_shape move)
  rw [← exactBranch] at effect
  have finalPC : final.rip =
      initial.cpu.rip + BitVec.ofNat 64 (if move.skip current then move.guardTarget else move.readPC) := by
    rw [effect]
    change (if condition.eval tested.flags then tested.rip + BitVec.ofNat 64 move.guardBranch.len + displacement
      else tested.rip + BitVec.ofNat 64 move.guardBranch.len) = _
    rw [test.1]
    by_cases skip : move.skip current
    · simpa only [skip, decide_true, ite_true] using target
    · simpa only [skip, decide_false, Bool.false_eq_true, ite_false] using fallthrough
  have finalLive : final.ms = none := by rw [effect]; exact test.2.2.2.2
  obtain ⟨a, aLen, checked, firstFree⟩ := replay_readfree (guardEncodings move).1 loaded atGuard running test.2.2.2.2
    (by cases move <;> exact True.intro)
  obtain ⟨b, bLen, branched, secondFree⟩ := replay_readfree (guardEncodings move).2 (test.2.2.2.1.symm ▸ loaded)
    testedPC test.2.2.2.2 finalLive (by cases move <;> exact True.intro)
  exact ⟨final, a ++ b, by simp [aLen, bLen], checked.append branched, firstFree.append secondFree, finalPC,
    by rw [effect]; exact test.2.2.1, by rw [effect]; exact test.2.2.2.1, finalLive⟩

end Snappy.UncompressBlock.X86_64
