import SnappyProofs.Uncompress.X86_64Path
import SnappyProofs.GetUncompressedLength.X86_64

namespace Snappy.Uncompress.X86_64

open X86

def readerCall : Instr := ⟨.call (.rel 0xfffffffffffff8a7), 5⟩
def decoderCall : Instr := ⟨.call (.rel 0xfffffffffffff8b6), 5⟩
def skipOnReaderError : Instr := ⟨.jcc .ne 91, 2⟩
def skipOnDecoderError : Instr := ⟨.jcc .ne 26, 2⟩
def loadCapacity : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rbx}), 3⟩
def removeHeader : Instr := ⟨.bin .sub .q (.reg .rdx) (.imm 24), 4⟩
def testLength : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax), 3⟩
def rejectHeader : Instr := ⟨.jcc .b 67, 2⟩
def rejectLength : Instr := ⟨.jcc .b 62, 2⟩
def tooSmallStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem checked_control :
    CheckedSite 36 readerCall ∧ CheckedSite 101 decoderCall ∧
    CheckedSite 41 Snappy.GetUncompressedLength.X86_64.testStatus ∧
    CheckedSite 44 skipOnReaderError ∧
    CheckedSite 56 loadCapacity ∧ CheckedSite 59 removeHeader ∧ CheckedSite 63 rejectHeader ∧
    CheckedSite 65 testLength ∧ CheckedSite 68 rejectLength ∧
    CheckedSite 106 Snappy.GetUncompressedLength.X86_64.testStatus ∧
    CheckedSite 109 skipOnDecoderError ∧ CheckedSite 132 tooSmallStatus := by
  decide +kernel

theorem call_effect (cpu : Cpu) (delta : Val) (live : cpu.ms = none)
    (canonicalTarget : canonical (cpu.rip + 5#64 + delta) = true) :
    step ⟨.call (.rel delta), 5⟩ cpu =
      (cpu.push .q (cpu.rip + 5#64)).setRip (cpu.rip + 5#64 + delta) := by
  simp [step, Cpu.stopped, live, canonicalTarget, Cpu.setRip]

theorem reader_target (base : Val) :
    (base + 36#64 + 5#64 + 0xfffffffffffff8a7#64) = readerBase base := by
  simp only [readerBase, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    show (36#64) + (5#64 + 0xfffffffffffff8a7#64) = -(1840#64) by decide +kernel]
  rfl

theorem decoder_target (base : Val) :
    (base + 101#64 + 5#64 + 0xfffffffffffff8b6#64) = decoderBase base := by
  simp only [decoderBase, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    show (101#64) + (5#64 + 0xfffffffffffff8b6#64) = -(1760#64) by decide +kernel]
  rfl

theorem branch_on_status (cpu : Cpu) (delta : Val) (live : cpu.ms = none)
    (target : canonical (cpu.rip + 3#64 + 2#64 + delta) = true) :
    step ⟨.jcc .ne delta, 2⟩ (step Snappy.GetUncompressedLength.X86_64.testStatus cpu) =
      ((cpu.undefBit.2).setFlags (Flags.logic .q cpu.regs.rax cpu.undefBit.1 cpu.flags)).setRip
        (if cpu.regs.rax = 0#64 then cpu.rip + 5#64 else cpu.rip + 3#64 + 2#64 + delta) := by
  rw [Snappy.GetUncompressedLength.X86_64.testStatus_effect _ live]
  simp [step, Cpu.stopped, live, Cpu.undefBit, Cpu.setFlags, Cpu.setRip,
    Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Cpu.setRipChecked, target]
  split
  · simp only [BitVec.add_assoc, show (3#64) + 2#64 = 5#64 by decide +kernel]
  · rfl

theorem loadCapacity_effect (cpu : Cpu) (live : cpu.ms = none) :
    step loadCapacity cpu =
      (cpu.setReg .q .rdx (cpu.mem.readSize .q cpu.regs.rbx)).setRip (cpu.rip + 3#64) := by
  simp [loadCapacity, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset, Regs.get]

theorem removeHeader_effect (cpu : Cpu) (live : cpu.ms = none) :
    step removeHeader cpu =
      ((cpu.setFlags (Flags.sub .q cpu.regs.rdx 24#64 cpu.flags)).setReg .q .rdx
        (cpu.regs.rdx - 24#64)).setRip (cpu.rip + 4#64) := by
  simp [removeHeader, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Flags.subResult, Regs.get]

theorem testLength_effect (cpu : Cpu) (live : cpu.ms = none) :
    step testLength cpu =
      (cpu.setFlags (Flags.sub .q cpu.regs.rdx cpu.regs.rax cpu.flags)).setRip (cpu.rip + 3#64) := by
  simp [testLength, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Regs.get]

theorem below_effect (cpu : Cpu) (delta : Val) (live : cpu.ms = none)
    (target : canonical (cpu.rip + 2#64 + delta) = true) :
    step ⟨.jcc .b delta, 2⟩ cpu =
      cpu.setRip (if cpu.flags.cf then cpu.rip + 2#64 + delta else cpu.rip + 2#64) := by
  simp [step, Cpu.stopped, live, Cc.eval, Cpu.setRipChecked, target, Cpu.setRip]
  split <;> rfl

theorem sub_carry (a b : Val) (flags : Flags) :
    (Flags.sub .q a b flags).cf = decide (a.toNat < b.toNat) := by
  simp [Flags.sub, Flags.subCF, Value.uval]

theorem capacity_refusal (capacity declared : Val) :
    (capacity.toNat < 24 ∨ (capacity - 24#64).toNat < declared.toNat) ↔
      capacity.toNat < 24 + declared.toNat := by
  by_cases small : capacity.toNat < 24
  · simp [small, show capacity.toNat < 24 + declared.toNat by omega]
  · have remaining : (capacity - 24#64).toNat = capacity.toNat - 24 := by
      exact BitVec.toNat_sub_of_le (show (24#64).toNat ≤ capacity.toNat from Nat.le_of_not_gt small)
    rw [remaining]
    omega

end Snappy.Uncompress.X86_64
