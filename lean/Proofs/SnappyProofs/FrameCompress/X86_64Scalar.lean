import SnappyProofs.FrameCompress.X86_64Path

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Site)

def assign (s : Cpu) (reg : GPR) (value : Val) (width : Nat) : Cpu :=
  { s with regs := s.regs.set reg value, rip := s.rip + BitVec.ofNat 64 width }

def subWord (s : Cpu) (reg : GPR) (value : Val) (width : Nat) : Cpu :=
  { assign s reg (s.regs.get reg - value) width with flags := Flags.sub .q (s.regs.get reg) value s.flags }

def moveWord (s : Cpu) (destination : GPR) (value : Val) (width : Nat) : Cpu :=
  assign s destination value width

set_option linter.unusedSimpArgs false in
theorem sub_immediate (s : Cpu) (reg : GPR) (value : Val) (length : Nat) (live : s.ms = none) :
    step ⟨.bin .sub .q (.reg reg) (.imm value), length⟩ s = subWord s reg value length := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Flags.subResult,
    Value.trunc_q, Value.writeView, subWord, assign]

set_option linter.unusedSimpArgs false in
theorem move_register (s : Cpu) (destination source : GPR) (length : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg destination) (.reg source), length⟩ s =
      moveWord s destination (s.regs.get source) length := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.trunc_q, Value.writeView, moveWord, assign]

set_option linter.unusedSimpArgs false in
theorem move_immediate (s : Cpu) (destination : GPR) (value : Val) (length : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg destination) (.imm value), length⟩ s = moveWord s destination value length := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.trunc_q, Value.writeView, moveWord, assign]

set_option linter.unusedSimpArgs false in
theorem lea_word (s : Cpu) (destination : GPR) (source : Ea) (length : Nat) (live : s.ms = none)
    (unlocked : source.lock = false) :
    step ⟨.lea .q destination source, length⟩ s =
      moveWord s destination (source.offset s (s.rip + BitVec.ofNat 64 length)) length := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, unlocked, Cpu.setRip, Cpu.setReg, Value.writeView, moveWord, assign]

theorem assign_ms (s : Cpu) (reg : GPR) (value : Val) (size : Nat) :
    (assign s reg value size).ms = s.ms := rfl

theorem assign_rip (s : Cpu) (reg : GPR) (value : Val) (size : Nat) :
    (assign s reg value size).rip = s.rip + BitVec.ofNat 64 size := rfl

end Snappy.FrameCompress.X86_64
