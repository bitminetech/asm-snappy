import SnappyProofs.Crc32c.X86_64Setup

namespace Snappy.Crc32c.X86_64

open X86

private theorem complement_rax (s : Cpu) (live : s.ms = none) :
    (executeAt 15 s).regs.rax = (~~~s.regs.rax.setWidth 32).setWidth 64 := by
  simp [executeAt, sites, step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.writeView,
    truncated .d, BitVec.setWidth_not (by decide : 32 ≤ 64)]

private theorem rotate_rax (s : Cpu) (live : s.ms = none) :
    (executeAt 16 s).regs.rax =
      ((s.regs.rax.setWidth 32 >>> 15) ||| (s.regs.rax.setWidth 32 <<< 17)).setWidth 64 := by
  have rotation : Flags.rotResult .ror .d (Value.trunc .d s.regs.rax) s.flags.cf 15 =
      ((s.regs.rax.setWidth 32 >>> 15) ||| (s.regs.rax.setWidth 32 <<< 17)).setWidth 64 := by
    rw [rotate_word, truncated .d]
    simp only [Size.bits, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  simp [executeAt, sites, step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.writeView,
    Flags.rotMasked, Flags.rotReduced, Size.bits, Cpu.undefBit, Cpu.setFlags, rotation,
    -BitVec.setWidth_or, -BitVec.setWidth_ushiftRight]
  rw [truncated .d]
  simp only [Size.bits, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

private theorem add_mask_rax (s : Cpu) (live : s.ms = none) :
    (executeAt 17 s).regs.rax = (s.regs.rax.setWidth 32 + 0xa282ead8#32).setWidth 64 := by
  have literal : Value.trunc .d 0xa282ead8#64 = 0xa282ead8#64 := by decide +kernel
  simp [executeAt, sites, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Regs.get, Regs.set, Value.writeView, Flags.addResult, literal, truncated .d,
    BitVec.setWidth_add]

def maskedState (s : Cpu) : Cpu := executeAt 17 (executeAt 16 (executeAt 15 s))

theorem masked_rax (s : Cpu) (live : s.ms = none) :
    (maskedState s).regs.rax = (SnappyProofs.Crc32c.maskWord (s.regs.rax.setWidth 32)).setWidth 64 := by
  have afterNot : (executeAt 15 s).ms = none := by
    simp [executeAt, sites, step, Cpu.stopped, live, Cpu.writeOperand, Cpu.setReg, Cpu.setRip]
  have afterRot : (executeAt 16 (executeAt 15 s)).ms = none := by
    simp [executeAt, sites, step, Cpu.stopped, live, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Cpu.undefBit, Cpu.setFlags, Flags.rotMasked]
  unfold maskedState
  rw [add_mask_rax _ afterRot, rotate_rax _ afterNot, complement_rax s live]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq,
    SnappyProofs.Crc32c.maskWord]

theorem store_result (s : Cpu) (live : s.ms = none) :
    executeAt 18 s =
      { s with
        rip := s.rip + 3#64
        mem := s.mem.writeSize .q s.regs.rsi s.regs.rax } := by
  simp [executeAt, sites, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip,
    Regs.get, Value.trunc_q, Ea.addr, Ea.offset, memArg]

theorem success_result (s : Cpu) (live : s.ms = none) :
    (executeAt 19 s).regs.rax = 0 := by
  have zero : Value.trunc .d 0#64 = 0#64 := by decide +kernel
  simp [executeAt, sites, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Cpu.undefBit, Regs.get, Regs.set, Value.writeView, zero]

theorem return_result (s : Cpu) (live : s.ms = none)
    (canonicalReturn : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    executeAt 20 s =
      { s with
        rip := s.mem.readSize .q s.regs.rsp
        regs := { s.regs with rsp := s.regs.rsp + 8#64 } } := by
  simp [executeAt, sites, step, Cpu.stopped, live, canonicalReturn, Cpu.readMem,
    Cpu.setReg, Regs.get, Regs.set, Value.writeView]

end Snappy.Crc32c.X86_64
