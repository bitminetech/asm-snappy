import SnappyProofs.FrameCompress.X86_64ScratchGate

namespace Snappy.FrameCompress.X86_64

open X86

def binaryResult (s : Cpu) (reg : GPR) (result : Val) (flags : Flags) (length : Nat) : Cpu :=
  { assign s reg result length with flags }

def subRegister (s : Cpu) (destination source : GPR) (length : Nat) : Cpu :=
  binaryResult s destination (s.regs.get destination - s.regs.get source)
    (Flags.sub .q (s.regs.get destination) (s.regs.get source) s.flags) length

def storeWord (s : Cpu) (size : Size) (address value : Val) (length : Nat) : Cpu :=
  { s with
    mem := s.mem.writeSize size address value
    rip := s.rip + BitVec.ofNat 64 length }

set_option linter.unusedSimpArgs false in
theorem subtract_register (s : Cpu) (destination source : GPR) (length : Nat) (live : s.ms = none) :
    step ⟨.bin .sub .q (.reg destination) (.reg source), length⟩ s =
      subRegister s destination source length := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Flags.subResult,
    Value.trunc_q, Value.writeView, subRegister, binaryResult, assign]

set_option linter.unusedSimpArgs false in
theorem literal32 (s : Cpu) (destination : GPR) (value : Val) (length : Nat) (live : s.ms = none) :
    step ⟨.mov .d (.reg destination) (.imm value), length⟩ s =
      assign s destination (value &&& Size.d.mask) length := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.trunc, Value.writeView, BitVec.and_assoc, assign]

set_option linter.unusedSimpArgs false in
theorem store_q (s : Cpu) (destination source : GPR) (offset : Val) (length : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some destination, disp := offset}) (.reg source), length⟩ s =
      storeWord s .q (s.regs.get destination + offset) (s.regs.get source) length := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Value.trunc_q, storeWord]

set_option linter.unusedSimpArgs false in
theorem cmov_register (s : Cpu) (condition : Cc) (destination source : GPR) (length : Nat)
    (live : s.ms = none) :
    step ⟨.cmov condition .q destination (.reg source), length⟩ s =
      assign s destination (if condition.eval s.flags then s.regs.get source else s.regs.get destination) length := by
  cases choice : condition.eval s.flags <;> simp [step, Cpu.stopped, live, choice, Op.lockIllegal,
    Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.trunc_q, Value.writeView, assign]

theorem direct_jump (s : Cpu) (delta : Val) (length : Nat) (live : s.ms = none)
    (target : canonical (s.rip + BitVec.ofNat 64 length + delta) = true) :
    step ⟨.jmp (.rel delta), length⟩ s = s.setRip (s.rip + BitVec.ofNat 64 length + delta) := by
  simp [step, Cpu.stopped, live, target, Cpu.setRipChecked, Cpu.setRip]

theorem sub_zero_flag (s : Cpu) (left right : Val) :
    (Flags.sub .q left right s.flags).zf = decide (left = right) := by
  rw [Bool.eq_iff_iff]
  simp only [Flags.sub, Flags.fromResult, Flags.subResult, Value.trunc_q, Value.isZero, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro diff
    bv_omega
  · intro same
    simp [same]

theorem cmp_above (s : Cpu) (left right : Val) :
    Cc.a.eval (Flags.sub .q left right s.flags) = decide (right.toNat < left.toNat) := by
  rw [Bool.eq_iff_iff]
  simp only [Cc.eval, compare_borrow, sub_zero_flag, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_eq]
  omega

def cmpWord (s : Cpu) (lhs rhs : Val) (len : Nat) : Cpu :=
  { s with flags := Flags.sub .q lhs rhs s.flags, rip := s.rip + BitVec.ofNat 64 len }

set_option linter.unusedSimpArgs false in
theorem compare_regs (s : Cpu) (left right : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg left) (.reg right), len⟩ s =
      cmpWord s (s.regs.get left) (s.regs.get right) len := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Value.trunc_q, cmpWord]

end Snappy.FrameCompress.X86_64
