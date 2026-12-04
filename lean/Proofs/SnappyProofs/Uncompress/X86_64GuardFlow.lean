import SnappyProofs.Uncompress.X86_64Spans

namespace Snappy.Uncompress.X86_64

open X86

def readerDecision (cpu : Cpu) : Cpu :=
  step skipOnReaderError (step Snappy.GetUncompressedLength.X86_64.testStatus cpu)

def limitInputs (cpu : Cpu) : Cpu :=
  step loadCapacity (step loadConsumed (step loadDeclared cpu))

def fixedDecision (cpu : Cpu) : Cpu := step rejectHeader (step removeHeader cpu)
def lengthDecision (cpu : Cpu) : Cpu := step rejectLength (step testLength cpu)

theorem reader_decision_effect (cpu : Cpu) (live : cpu.ms = none)
    (target : canonical (cpu.rip + 96#64) = true) :
    let result := readerDecision cpu
    result.ms = none ∧ result.rip = (if cpu.regs.rax = 0#64 then cpu.rip + 5#64 else cpu.rip + 96#64) ∧
      result.regs = cpu.regs ∧ result.mem = cpu.mem := by
  have jump : canonical (cpu.rip + 3#64 + 2#64 + 91#64) = true := by
    simpa [BitVec.add_assoc] using target
  unfold readerDecision skipOnReaderError
  rw [branch_on_status cpu 91 live jump]
  simp [Cpu.undefBit, Cpu.setFlags, Cpu.setRip, live, BitVec.add_assoc]

theorem limits_effect (cpu : Cpu) (live : cpu.ms = none) :
    let result := limitInputs cpu
    result.ms = none ∧ result.rip = cpu.rip + 13#64 ∧ result.regs.rsp = cpu.regs.rsp ∧
      result.regs.rbx = cpu.regs.rbx ∧
      result.regs.rax = cpu.mem.readSize .q (cpu.regs.rsp + 16#64) ∧
      result.regs.rcx = cpu.mem.readSize .q (cpu.regs.rsp + 24#64) ∧
      result.regs.rdx = cpu.mem.readSize .q cpu.regs.rbx ∧ result.mem = cpu.mem := by
  unfold limitInputs
  rw [loadDeclared_effect _ live, loadConsumed_effect, loadCapacity_effect]
  · simp [Cpu.setReg, Regs.set, Cpu.setRip, live, BitVec.add_assoc]
  · exact live
  · exact live

theorem fixed_decision_effect (cpu : Cpu) (live : cpu.ms = none)
    (target : canonical (cpu.rip + 73#64) = true) :
    let result := fixedDecision cpu
    result.ms = none ∧ result.rip = (if cpu.regs.rdx.toNat < 24 then cpu.rip + 73#64 else cpu.rip + 6#64) ∧
      result.regs.rsp = cpu.regs.rsp ∧ result.regs.rbx = cpu.regs.rbx ∧
      result.regs.rax = cpu.regs.rax ∧ result.regs.rcx = cpu.regs.rcx ∧
      result.regs.rdx = cpu.regs.rdx - 24#64 ∧ result.mem = cpu.mem := by
  unfold fixedDecision rejectHeader
  rw [removeHeader_effect _ live, below_effect]
  · simp [Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, live, sub_carry, BitVec.add_assoc]
  · exact live
  · simpa [Cpu.setReg, Cpu.setRip, BitVec.add_assoc] using target

theorem length_decision_effect (cpu : Cpu) (live : cpu.ms = none)
    (target : canonical (cpu.rip + 67#64) = true) :
    let result := lengthDecision cpu
    result.ms = none ∧
      result.rip = (if cpu.regs.rdx.toNat < cpu.regs.rax.toNat then cpu.rip + 67#64 else cpu.rip + 5#64) ∧
      result.regs = cpu.regs ∧ result.mem = cpu.mem := by
  unfold lengthDecision rejectLength
  rw [testLength_effect _ live, below_effect]
  · simp [Cpu.setRip, Cpu.setFlags, live, sub_carry, BitVec.add_assoc]
  · exact live
  · simpa [Cpu.setRip, BitVec.add_assoc] using target

end Snappy.Uncompress.X86_64
