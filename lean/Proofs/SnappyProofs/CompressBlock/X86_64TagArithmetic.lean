import SnappyProofs.CompressBlock.X86_64RegisterOps

namespace Snappy.CompressBlock.X86_64

open X86

def wordShift (k : ShiftKind) (reg : GPR) (count : BitVec 8) : Instr :=
  ⟨.shift k .q (.reg reg) (.imm8 count), 4⟩

set_option linter.unusedSimpArgs false in
theorem shiftLeft_tag (s : Cpu) (reg : GPR) (count : BitVec 8) (fit : count.toNat < 64)
    (live : s.ms = none) :
    let t := step (wordShift .shl reg count) s
    t.regs = s.regs.set reg (s.regs.get reg <<< count.toNat) ∧
      t.mem = s.mem ∧ t.ms = none ∧ t.rip = s.rip + 4#64 := by
  have shift : Flags.shiftCount .q count = count.toNat := by
    simp [Flags.shiftCount, Nat.mod_eq_of_lt fit]
  have unlock : (Op.shift .shl .q (.reg reg) (.imm8 count)).lockIllegal = false := rfl
  simp only [wordShift, step, Cpu.stopped, live, Option.isSome_none, unlock, Bool.false_eq_true,
    ite_false, shift, Cpu.readOperand, Cpu.getReg, Value.trunc_q]
  split <;> simp [Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.writeView, live]

set_option linter.unusedSimpArgs false in
theorem shiftRight_tag (s : Cpu) (reg : GPR) (count : BitVec 8) (fit : count.toNat < 64)
    (live : s.ms = none) :
    let t := step (wordShift .shr reg count) s
    t.regs = s.regs.set reg (s.regs.get reg >>> count.toNat) ∧
      t.mem = s.mem ∧ t.ms = none ∧ t.rip = s.rip + 4#64 := by
  have shift : Flags.shiftCount .q count = count.toNat := by
    simp [Flags.shiftCount, Nat.mod_eq_of_lt fit]
  have unlock : (Op.shift .shr .q (.reg reg) (.imm8 count)).lockIllegal = false := rfl
  simp only [wordShift, step, Cpu.stopped, live, Option.isSome_none, unlock, Bool.false_eq_true,
    ite_false, shift, Cpu.readOperand, Cpu.getReg, Value.trunc_q]
  split <;> simp [Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.writeView, live]

set_option linter.unusedSimpArgs false in
theorem orReg_tag (s : Cpu) (dest source : GPR) (length : Nat) (live : s.ms = none) :
    let t := step ⟨.bin .or .q (.reg dest) (.reg source), length⟩ s
    t.regs = s.regs.set dest (s.regs.get dest ||| s.regs.get source) ∧
      t.mem = s.mem ∧ t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 length := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.writeView, Value.trunc_q]

set_option linter.unusedSimpArgs false in
theorem orImm_tag (s : Cpu) (dest : GPR) (immediate : Val) (length : Nat) (live : s.ms = none) :
    let t := step ⟨.bin .or .q (.reg dest) (.imm immediate), length⟩ s
    t.regs = s.regs.set dest (s.regs.get dest ||| immediate) ∧
      t.mem = s.mem ∧ t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 length := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.writeView, Value.trunc_q]

end Snappy.CompressBlock.X86_64
