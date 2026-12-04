import SnappyProofs.UncompressBlock.X86_64PublicLiveArithmetic

namespace Snappy.UncompressBlock.X86_64

set_option linter.unusedSimpArgs false

open X86

private def unaryValue (kind : UnKind) (width : Size) (a : Val) : Val :=
  if kind = .inc then Flags.addResult width a 1 else Flags.subResult width a 1

private def unaryFlags (kind : UnKind) (width : Size) (a : Val) (before : Flags) : Flags :=
  if kind = .inc then Flags.inc width a before else Flags.dec width a before

theorem unaryTransfer {left right : Cpu} {wanted : List LiveField}
    {kind : UnKind} {width : Size} {dest : GPR} {high : Bool} {len : Nat}
    (ips : left.rip = right.rip) (memory : left.mem = right.mem)
    (running₁ : left.ms = none) (running₂ : right.ms = none)
    (ordinary : unaryLive kind = true)
    (transfer : TransferAgreement ⟨.un kind width (.reg dest high), len⟩ wanted left right) :
    Synchronized wanted (step ⟨.un kind width (.reg dest high), len⟩ left)
      (step ⟨.un kind width (.reg dest high), len⟩ right) := by
  let target := right.rip + BitVec.ofNat 64 len
  let a := right.getReg width dest high
  have used := transfer.1.reg (r := dest) (by simp [staticUsed, operandUsed])
  have arg : left.getReg width dest high = a := by simp only [Cpu.getReg, a, used]
  let first := left.setFlags (unaryFlags kind width a left.flags)
  let second := right.setFlags (unaryFlags kind width a right.flags)
  have retained : ExistingAgreement first second wanted (destinationSet width (.reg dest high)) := by
    intro field listed unchanged
    cases field with
    | reg r =>
      exact transfer.2 (.reg r) listed (by simp [staticSet, unchanged])
    | carry =>
      have cf := transfer.2 .carry listed (by simp [staticSet, unchanged])
      have keep (flags : Flags) : (unaryFlags kind width a flags).cf = flags.cf := by
        unfold unaryFlags
        split <;> rfl
      change (if (unaryFlags kind width a left.flags).cf then 1 else 0) =
        (if (unaryFlags kind width a right.flags).cf then 1 else 0)
      rw [keep, keep]
      exact cf
    | zero =>
      change (if (unaryFlags kind width a left.flags).zf then 1 else 0) =
        (if (unaryFlags kind width a right.flags).zf then 1 else 0)
      unfold unaryFlags
      split <;> rfl
  have after : Synchronized wanted (first.setReg width dest (unaryValue kind width a) high)
      (second.setReg width dest (unaryValue kind width a) high) :=
    ⟨⟨ips, running₁.trans running₂.symm, writeRegisterFields retained⟩, memory⟩
  have moving : left.rip + BitVec.ofNat 64 len = target := congrArg (fun pc => pc + BitVec.ofNat 64 len) ips
  have unlocked : (Op.un kind width (.reg dest high)).lockIllegal = false := by cases kind <;> rfl
  cases kind <;> try contradiction
  all_goals
    simpa only [step, Cpu.stopped, running₁, running₂, Option.isSome_none, Bool.false_eq_true,
      unlocked, Cpu.readOperand, Cpu.writeOperand, moving, arg, target, unaryValue, unaryFlags,
      first, second, a, ite_true, ite_false, reduceCtorEq] using after.advance (target := target)

private def amountValue (width : Size) (amount : ShiftAmt) (s : Cpu) : Nat :=
  Flags.shiftCount width (match amount with
    | .imm8 value => value
    | .cl => (s.getReg .b .rcx).setWidth 8)

private def shiftValue (kind : ShiftKind) (width : Size) (a : Val) (count : Nat) : Val :=
  match kind with
  | .shl => Value.trunc width (a <<< count)
  | .shr => Value.trunc width a >>> count
  | .sar => Value.sar width a count

private def shiftContext (kind : ShiftKind) (width : Size) (a : Val) (count : Nat) (s : Cpu) : Cpu :=
  if count = 0 then s else
    let (cf, first) := s.undefBit
    let (oflag, second) := first.undefBit
    let (af, third) := second.undefBit
    third.setFlags (Flags.shiftFlags kind width a (shiftValue kind width a count) count cf oflag af third.flags)

private theorem shiftKeeps (kind : ShiftKind) (width : Size) (a : Val) (count : Nat) (s : Cpu) :
    let context := shiftContext kind width a count s
    context.regs = s.regs ∧ context.rip = s.rip ∧ context.ms = s.ms ∧ context.mem = s.mem := by
  unfold shiftContext
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem shiftTransfer {left right : Cpu} {wanted : List LiveField}
    {kind : ShiftKind} {width : Size} {dest : GPR} {high : Bool} {len : Nat} {amount : ShiftAmt}
    (ips : left.rip = right.rip) (memory : left.mem = right.mem)
    (running₁ : left.ms = none) (running₂ : right.ms = none)
    (notObserved : wanted.all LiveField.isRegister = true)
    (transfer : TransferAgreement ⟨.shift kind width (.reg dest high) amount, len⟩ wanted left right) :
    Synchronized wanted (step ⟨.shift kind width (.reg dest high) amount, len⟩ left)
      (step ⟨.shift kind width (.reg dest high) amount, len⟩ right) := by
  let target := right.rip + BitVec.ofNat 64 len
  let a := right.getReg width dest high
  let count := amountValue width amount right
  have used : left.regs.get dest = right.regs.get dest := by
    apply transfer.1.reg
    cases amount <;> simp [staticUsed, operandUsed]
  have agreeSource : left.getReg width dest high = a := by simp only [Cpu.getReg, a, used]
  have agreeCount : amountValue width amount left = count := by
    cases amount
    · rfl
    · have cl := transfer.1.reg (r := .rcx) (by simp [staticUsed])
      simp only [amountValue, Cpu.getReg, cl, count]
  let f := shiftContext kind width a count left
  let g := shiftContext kind width a count right
  have keepL := shiftKeeps kind width a count left
  have keepR := shiftKeeps kind width a count right
  have retained : ExistingAgreement f g wanted (destinationSet width (.reg dest high)) := by
    intro field listed unchanged
    have isReg := List.all_eq_true.mp notObserved field listed
    cases field with
    | reg r =>
      change f.regs.get r = g.regs.get r
      rw [keepL.1, keepR.1]
      exact transfer.2 (.reg r) listed unchanged
    | carry => contradiction
    | zero => contradiction
  have after : Synchronized wanted (f.setReg width dest (shiftValue kind width a count) high)
      (g.setReg width dest (shiftValue kind width a count) high) :=
    ⟨⟨keepL.2.1.trans (ips.trans keepR.2.1.symm),
      keepL.2.2.1.trans (running₁.trans (running₂.symm.trans keepR.2.2.1.symm)),
      writeRegisterFields retained⟩, keepL.2.2.2.trans (memory.trans keepR.2.2.2.symm)⟩
  have moving : left.rip + BitVec.ofNat 64 len = target := congrArg (fun pc => pc + BitVec.ofNat 64 len) ips
  have model (s : Cpu) (live : s.ms = none) :
      step ⟨.shift kind width (.reg dest high) amount, len⟩ s =
        ((shiftContext kind width (s.getReg width dest high) (amountValue width amount s) s).setReg width dest
          (shiftValue kind width (s.getReg width dest high) (amountValue width amount s)) high).setRip
            (s.rip + BitVec.ofNat 64 len) := by
    have unlocked : (Op.shift kind width (.reg dest high) amount).lockIllegal = false := by cases kind <;> rfl
    simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, ite_false, unlocked,
      Cpu.readOperand, Cpu.writeOperand]
    let n := amountValue width amount s
    let value := shiftValue kind width (s.getReg width dest high) n
    let next := s.rip + BitVec.ofNat 64 len
    let first := s.undefBit.2
    let second := first.undefBit.2
    let third := second.undefBit.2
    let flags := Flags.shiftFlags kind width (s.getReg width dest high) value n
      s.undefBit.1 first.undefBit.1 second.undefBit.1 third.flags
    change (if n = 0 then (s.setReg width dest value high).setRip next
        else ((third.setFlags flags).setReg width dest value high).setRip next) =
      ((if n = 0 then s else third.setFlags flags).setReg width dest value high).setRip next
    by_cases zero : n = 0
    · simp only [ite_eq_left zero]
    · simp only [ite_eq_right zero]
  rw [model left running₁, model right running₂, moving, agreeSource, agreeCount]
  exact after.advance

end Snappy.UncompressBlock.X86_64
