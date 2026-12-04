import X86.Semantics
import SnappyProofs.FrameCompressSize

namespace Snappy.FrameCompressSize.X86_64

open X86

private theorem add_cf (left right : Val) (flags : Flags) :
    (Flags.add .q left right flags).cf = carry left right := by
  simp [Flags.add, Flags.addCF, Value.uval, Size.bits, carry, BitVec.uaddOverflow]

/-- The decoded first ADD writes the wrapped count and produces the rounding guard. -/
theorem round_add (state : Cpu) (running : state.ms = none) :
    let out := step ⟨.bin .add .q (.reg .rcx) (.imm 65535), 7⟩ state
    out.getReg .q .rcx = state.getReg .q .rcx + 65535 ∧
      out.flags.cf = carry (state.getReg .q .rcx) 65535 ∧
      out.rip = state.rip + 7 ∧ out.mem = state.mem ∧ out.ms = none := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, Operand.isMem, wellFormed2,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Regs.get, Regs.set, Flags.addResult, add_cf]

/-- The decoded second ADD writes the wrapped result and produces the size guard. -/
theorem total_add (state : Cpu) (running : state.ms = none) :
    let out := step ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩ state
    out.getReg .q .rax = state.getReg .q .rax + state.getReg .q .rcx ∧
      out.flags.cf = carry (state.getReg .q .rax) (state.getReg .q .rcx) ∧
      out.rip = state.rip + 3 ∧ out.mem = state.mem ∧ out.ms = none := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, Operand.isMem, wellFormed2,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Regs.get, Regs.set, Flags.addResult, add_cf]

/-- Both decoded two-byte JB instructions take the path selected by carry. -/
theorem carry_branch (state : Cpu) (displacement : Val) (running : state.ms = none)
    (validTarget : canonical (state.rip + 2#64 + displacement) = true) :
    let out := step ⟨.jcc .b displacement, 2⟩ state
    out.rip = (if state.flags.cf then state.rip + 2 + displacement else state.rip + 2) ∧
      out.ms = none ∧ out.mem = state.mem := by
  by_cases carrySet : state.flags.cf
  · simp [step, Cpu.stopped, running, Op.lockIllegal, Cc.eval, Cpu.setRipChecked, carrySet, validTarget]
  · simp [step, Cpu.stopped, running, Op.lockIllegal, Cc.eval, Cpu.setRip, carrySet]

end Snappy.FrameCompressSize.X86_64
