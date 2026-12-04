import SnappyProofs.Compress.X86_64Guards

namespace Snappy.Compress.X86_64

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

end Snappy.Compress.X86_64
