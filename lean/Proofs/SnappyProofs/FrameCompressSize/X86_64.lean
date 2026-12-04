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


/-- The decoded SHR computes the number of chunks from the rounded count. -/
theorem shift_chunks (state : Cpu) (running : state.ms = none) :
    let out := step ⟨.shift .shr .q (.reg .rcx) (.imm8 16), 4⟩ state
    out.regs.rcx = state.regs.rcx >>> 16 ∧ out.regs.rax = state.regs.rax ∧
      out.rip = state.rip + 4 ∧ out.mem = state.mem ∧ out.ms = none := by
  have count : Flags.shiftCount .q 16#8 = 16 := rfl
  simp [step, Cpu.stopped, running, count, Cpu.undefBit, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get, Regs.set]

private theorem mul_eight (x : Val) : x * 8#64 = x <<< 3 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

/-- The decoded LEA adds the fixed overhead to eight bytes per chunk. -/
theorem chunk_overhead (state : Cpu) (running : state.ms = none) :
    let out := step ⟨.lea .q .rcx { index := some .rcx, scale := .s8, disp := 34 }, 8⟩ state
    out.regs.rcx = (state.regs.rcx <<< 3) + 34 ∧ out.regs.rax = state.regs.rax ∧
      out.rip = state.rip + 8 ∧ out.mem = state.mem ∧ out.ms = none := by
  simp [step, Cpu.stopped, running, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Ea.offset,
    Scale.toVal, mul_eight]

/-- The output instruction writes exactly the u64 to the address in RSI. -/
theorem write_result (state : Cpu) (running : state.ms = none) :
    let out := step ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩ state
    out.mem = state.mem.writeSize .q state.regs.rsi state.regs.rax ∧
      out.regs = state.regs ∧ out.rip = state.rip + 3 ∧ out.ms = none := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset]

/-- RET consumes the one caller return word and preserves memory. -/
theorem return_to_caller (state : Cpu) (running : state.ms = none)
    (validReturn : canonical (state.mem.readSize .q state.regs.rsp) = true) :
    let out := step ⟨.ret, 1⟩ state
    out.rip = state.mem.readSize .q state.regs.rsp ∧
      out.regs = { state.regs with rsp := state.regs.rsp + 8 } ∧
      out.mem = state.mem ∧ out.ms = none := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.readMem, Cpu.setReg, Regs.get,
    Regs.set, validReturn]

end Snappy.FrameCompressSize.X86_64
