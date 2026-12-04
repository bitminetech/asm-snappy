import SnappyProofs.UncompressBlock.X86_64LiteralTag

namespace Snappy.UncompressBlock.X86_64

open X86

inductive LimitCheck where
  | longField | literalInput | literalOutput | copyPrefix | copyOutput
  deriving DecidableEq

def LimitCheck.start : LimitCheck → Nat
  | .longField => 64
  | .literalInput => 106
  | .literalOutput => 121
  | .copyPrefix => 285
  | .copyOutput => 296

def LimitCheck.limitReg : LimitCheck → GPR
  | .longField | .literalInput => .r8
  | .literalOutput | .copyOutput => .r10
  | .copyPrefix => .r11

def LimitCheck.cursorReg : LimitCheck → GPR
  | .longField | .literalInput => .rdx
  | .literalOutput | .copyOutput => .r11
  | .copyPrefix => .r9

def LimitCheck.amountReg : LimitCheck → GPR
  | .longField | .copyPrefix => .rsi
  | .literalInput | .literalOutput | .copyOutput => .rdi

def LimitCheck.copyEnd (kind : LimitCheck) : Instr :=
  ⟨.mov .q (.reg .rax) (.reg kind.limitReg), 3⟩

def LimitCheck.subtractCursor (kind : LimitCheck) : Instr :=
  ⟨.bin .sub .q (.reg .rax) (.reg kind.cursorReg), 3⟩

def LimitCheck.compareAmount (kind : LimitCheck) : Instr :=
  if kind = .longField then
    ⟨.bin .cmp .q (.reg .rax) (.reg kind.amountReg), 3⟩
  else
    ⟨.bin .cmp .q (.reg kind.amountReg) (.reg .rax), 3⟩

def LimitCheck.branchWidth : LimitCheck → Nat
  | .copyPrefix | .copyOutput => 2
  | _ => 6

def LimitCheck.next (kind : LimitCheck) : Nat := kind.start + 9 + kind.branchWidth

def LimitCheck.branchFailure (kind : LimitCheck) : Instr :=
  ⟨.jcc (if kind = .longField then .b else .a) (BitVec.ofNat 64 (379 - kind.next)), kind.branchWidth⟩

set_option maxHeartbeats 4000000 in
private theorem limitSites (kind : LimitCheck) :
    AtEncoding kind.start kind.copyEnd ∧ AtEncoding (kind.start + 3) kind.subtractCursor ∧
      AtEncoding (kind.start + 6) kind.compareAmount ∧ AtEncoding (kind.start + 9) kind.branchFailure := by
  cases kind <;> decide +kernel

set_option linter.unusedSimpArgs false in
private theorem move_q (state : Cpu) (dst src : GPR) (running : state.ms = none) :
    step ⟨.mov .q (.reg dst) (.reg src), 3⟩ state =
      { state with regs := state.regs.set dst (state.regs.get src)
                   rip := state.rip + 3 } := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, Operand.isMem, wellFormed2,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc_q]

set_option linter.unusedSimpArgs false in
private theorem subtract_q (state : Cpu) (dst src : GPR) (running : state.ms = none) :
    step ⟨.bin .sub .q (.reg dst) (.reg src), 3⟩ state =
      { state with regs := state.regs.set dst (state.regs.get dst - state.regs.get src)
                   rip := state.rip + 3
                   flags := Flags.sub .q (state.regs.get dst) (state.regs.get src) state.flags } := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, Operand.isMem, wellFormed2, Flags.subResult,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Value.writeView, Value.trunc_q]

def LimitCheck.available (kind : LimitCheck) (state : Cpu) : Val :=
  state.regs.get kind.limitReg - state.regs.get kind.cursorReg

def LimitCheck.amount (kind : LimitCheck) (state : Cpu) : Val :=
  state.regs.get kind.amountReg

private theorem cursor_not_scratch (kind : LimitCheck) : kind.cursorReg ≠ .rax := by
  cases kind <;> decide

private theorem amount_not_scratch (kind : LimitCheck) : kind.amountReg ≠ .rax := by
  cases kind <;> decide

private theorem branch_distance (kind : LimitCheck) :
    BitVec.ofNat 64 (kind.start + 9) + BitVec.ofNat 64 kind.branchWidth +
      BitVec.ofNat 64 (379 - kind.next) = 379#64 := by
  cases kind <;> decide

private theorem branch_fallthrough (kind : LimitCheck) :
    BitVec.ofNat 64 (kind.start + 9) + BitVec.ofNat 64 kind.branchWidth = BitVec.ofNat 64 kind.next := by
  rw [← BitVec.ofNat_add]
  rfl

private theorem guard_amount {a b : Val} {flags : Flags} (mode : Bool) :
    (if mode then Cc.b.eval (Flags.sub .q a b flags) else Cc.a.eval (Flags.sub .q b a flags)) =
      decide (a.toNat < b.toNat) := by
  cases mode
  · by_cases equal : b = a
    · subst b
      simp [Cc.eval, compare_q_borrow, compare_zero]
    · have different : b.toNat ≠ a.toNat := fun h => equal (BitVec.eq_of_toNat_eq h)
      by_cases less : a.toNat < b.toNat
      · have order : ¬ b.toNat < a.toNat := by omega
        simp [Cc.eval, compare_q_borrow, compare_zero, equal, order, less]
      · have order : b.toNat < a.toNat := by omega
        simp [Cc.eval, compare_q_borrow, compare_zero, equal, order, less]
  · simp [Cc.eval, compare_q_borrow]

private theorem compare_limit (kind : LimitCheck) (state : Cpu) (live : state.ms = none)
    (avail : state.regs.rax = kind.available state) :
    let compared := step kind.compareAmount state
    compared = { state with
      flags := if kind = .longField then Flags.sub .q (kind.available state) (kind.amount state) state.flags
               else Flags.sub .q (kind.amount state) (kind.available state) state.flags
      rip := state.rip + 3 } := by
  cases kind <;>
    simp [LimitCheck.compareAmount, LimitCheck.amount, LimitCheck.amountReg, Regs.get,
      compare_q _ _ _ _ live, avail]

private theorem amount_unchanged (kind : LimitCheck) (regs : Regs) (value : Val) :
    (regs.set .rax value).get kind.amountReg = regs.get kind.amountReg := by
  cases kind <;> rfl

private theorem cursor_unchanged (kind : LimitCheck) (regs : Regs) (value : Val) :
    (regs.set .rax value).get kind.cursorReg = regs.get kind.cursorReg := by
  cases kind <;> rfl

/-- The checked byte span controls either the normal successor or refusal.
The limit and cursor are represented as a distance in the caller's span. -/
theorem replay_limit {initial : CallState} {current : Cpu} (kind : LimitCheck)
    (entry : CallEntry initial) (image : ImageLoaded initial.cpu.rip current.mem)
    (running : current.ms = none) (entryPC : current.rip = initial.cpu.rip + BitVec.ofNat 64 kind.start) :
    ∃ final trace, trace.length = 4 ∧ Traced initial.cpu.rip trace current final ∧ ReadFree trace ∧
      final.rip = initial.cpu.rip +
        (if (kind.available current).toNat < (kind.amount current).toNat then 379#64
         else BitVec.ofNat 64 kind.next) ∧
      final.regs = current.regs.set .rax (kind.available current) ∧
      final.mem = current.mem ∧ final.ms = none := by
  let base := initial.cpu.rip
  let moved := step kind.copyEnd current
  have moveEffect : moved = { current with
      regs := current.regs.set .rax (current.regs.get kind.limitReg)
      rip := current.rip + 3 } :=
    move_q current .rax kind.limitReg running
  have movePC : moved.rip = base + BitVec.ofNat 64 (kind.start + 3) := by
    rw [moveEffect]
    change current.rip + 3#64 = _
    rw [entryPC, BitVec.ofNat_add, BitVec.add_assoc]
  have moveMem : moved.mem = current.mem := by rw [moveEffect]
  have moveLive : moved.ms = none := by rw [moveEffect]; exact running
  let diff := step kind.subtractCursor moved
  have subEffect : diff =
      { moved with regs := current.regs.set .rax (kind.available current)
                   flags := Flags.sub .q (current.regs.get kind.limitReg) (current.regs.get kind.cursorReg) moved.flags
                   rip := moved.rip + 3 } := by
    change step ⟨.bin .sub .q (.reg .rax) (.reg kind.cursorReg), 3⟩ moved = _
    rw [subtract_q _ _ _ moveLive]
    have movedRax : moved.regs.get .rax = current.regs.get kind.limitReg := by rw [moveEffect]; rfl
    have movedCursor : moved.regs.get kind.cursorReg = current.regs.get kind.cursorReg := by
      rw [moveEffect, cursor_unchanged]
    rw [movedRax, movedCursor, moveEffect]
    rfl
  have diffPC : diff.rip = base + BitVec.ofNat 64 (kind.start + 6) := by
    rw [subEffect]
    change moved.rip + 3#64 = _
    rw [movePC, BitVec.add_assoc, ← BitVec.ofNat_add]
  have diffMem : diff.mem = current.mem := by rw [subEffect]; exact moveMem
  have diffLive : diff.ms = none := by rw [subEffect]; exact moveLive
  have diffRegs : diff.regs = current.regs.set .rax (kind.available current) := by rw [subEffect]
  have diffRax : diff.regs.rax = kind.available current := by rw [diffRegs]; rfl
  have diffAmount : kind.amount diff = kind.amount current := by
    unfold LimitCheck.amount
    rw [diffRegs, amount_unchanged]
  have diffDist : kind.available diff = kind.available current := by
    unfold LimitCheck.available
    rw [diffRegs, cursor_unchanged]
    cases kind <;> rfl
  let compared := step kind.compareAmount diff
  have compareEffect := compare_limit kind diff diffLive (diffRax.trans diffDist.symm)
  change compared = _ at compareEffect
  have cmpPC : compared.rip = base + BitVec.ofNat 64 (kind.start + 9) := by
    rw [compareEffect]
    change diff.rip + 3#64 = _
    rw [diffPC, BitVec.add_assoc, ← BitVec.ofNat_add]
  have cmpMem : compared.mem = current.mem := by rw [compareEffect]; exact diffMem
  have cmpLive : compared.ms = none := by rw [compareEffect]; exact diffLive
  let condition := if kind = .longField then Cc.b else Cc.a
  let displacement := BitVec.ofNat 64 (379 - kind.next)
  have targetPC : compared.rip + BitVec.ofNat 64 kind.branchWidth + displacement = base + 379#64 := by
    rw [cmpPC, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 (kind.start + 9))]
    exact congrArg (base + ·) (branch_distance kind)
  have targetValid : canonical (compared.rip + BitVec.ofNat 64 kind.branchWidth + displacement) = true := by
    rw [targetPC]
    exact code_address entry (show 379 < 385 by decide)
  have branchTaken : condition.eval compared.flags =
      decide ((kind.available current).toNat < (kind.amount current).toNat) := by
    rw [compareEffect]
    change condition.eval (if kind = .longField then _ else _) = _
    rw [diffDist, diffAmount]
    by_cases mode : kind = .longField
    · simpa [condition, mode] using guard_amount (a := kind.available current) (b := kind.amount current)
        (flags := diff.flags) true
    · simpa [condition, mode] using guard_amount (a := kind.available current) (b := kind.amount current)
        (flags := diff.flags) false
  let final := step kind.branchFailure compared
  have branchEffect := branch compared condition displacement kind.branchWidth cmpLive targetValid
  change final = _ at branchEffect
  have finalPC : final.rip = base +
      (if (kind.available current).toNat < (kind.amount current).toNat then 379#64
       else BitVec.ofNat 64 kind.next) := by
    rw [branchEffect]
    change (if condition.eval compared.flags then compared.rip + BitVec.ofNat 64 kind.branchWidth + displacement
      else compared.rip + BitVec.ofNat 64 kind.branchWidth) = _
    by_cases taken : (kind.available current).toNat < (kind.amount current).toNat
    · simp [branchTaken, taken, targetPC]
    · simp [branchTaken, taken, cmpPC, BitVec.add_assoc, branch_fallthrough]
  have finalLive : final.ms = none := by rw [branchEffect]; exact cmpLive
  have encoded := limitSites kind
  obtain ⟨a, aLen, movedTrace, aFree⟩ := replay_readfree encoded.1 image entryPC running moveLive
    (by cases kind <;> exact True.intro)
  obtain ⟨b, bLen, subTrace, bFree⟩ := replay_readfree encoded.2.1 (moveMem.symm ▸ image) movePC moveLive diffLive
    (by cases kind <;> exact True.intro)
  obtain ⟨c, cLen, compareTrace, cFree⟩ := replay_readfree encoded.2.2.1 (diffMem.symm ▸ image) diffPC diffLive cmpLive
    (by cases kind <;> exact True.intro)
  obtain ⟨d, dLen, branchTrace, dFree⟩ := replay_readfree encoded.2.2.2 (cmpMem.symm ▸ image) cmpPC cmpLive finalLive
    (by cases kind <;> exact True.intro)
  exact ⟨final, a ++ b ++ c ++ d, by simp [aLen, bLen, cLen, dLen],
    ((movedTrace.append subTrace).append compareTrace).append branchTrace,
    ((aFree.append bFree).append cFree).append dFree, finalPC,
    by rw [branchEffect, compareEffect]; exact diffRegs,
    by rw [branchEffect]; exact cmpMem, finalLive⟩


end Snappy.UncompressBlock.X86_64
