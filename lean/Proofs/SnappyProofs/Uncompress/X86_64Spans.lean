import SnappyProofs.Uncompress.X86_64Invocation

namespace Snappy.Uncompress.X86_64

open X86

def stackOperand (offset : Val) : Operand := .mem {base := some .rsp, disp := offset}

def advanceInput : Instr := ⟨.bin .add .q (stackOperand 0) (.reg .rcx), 4⟩
def shrinkInput : Instr := ⟨.bin .sub .q (stackOperand 8) (.reg .rcx), 5⟩
def locateOutput : Instr := ⟨.lea .q .rdx {base := some .rbx, disp := 24}, 4⟩
def storeOutputBase : Instr := ⟨.mov .q (stackOperand 16) (.reg .rdx), 5⟩
def storeOutputSize : Instr := ⟨.mov .q (stackOperand 24) (.reg .rax), 5⟩
def setSourceSpan : Instr := ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩
def setOutputSpan : Instr := ⟨.lea .q .rsi {base := some .rsp, disp := 16}, 5⟩
def loadDeclared : Instr := ⟨.mov .q (.reg .rax) (stackOperand 16), 5⟩
def loadConsumed : Instr := ⟨.mov .q (.reg .rcx) (stackOperand 24), 5⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem checked_spans :
    CheckedSite 46 loadDeclared ∧ CheckedSite 51 loadConsumed ∧
    CheckedSite 70 advanceInput ∧ CheckedSite 74 shrinkInput ∧ CheckedSite 79 locateOutput ∧
    CheckedSite 83 storeOutputBase ∧ CheckedSite 88 storeOutputSize ∧
    CheckedSite 93 setSourceSpan ∧ CheckedSite 96 setOutputSpan := by
  decide +kernel

theorem loadDeclared_effect (cpu : Cpu) (live : cpu.ms = none) :
    step loadDeclared cpu =
      (cpu.setReg .q .rax (cpu.mem.readSize .q (cpu.regs.rsp + 16#64))).setRip (cpu.rip + 5#64) := by
  simp [loadDeclared, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.readMem, stackOperand, Ea.addr, Ea.offset, Regs.get]

theorem loadConsumed_effect (cpu : Cpu) (live : cpu.ms = none) :
    step loadConsumed cpu =
      (cpu.setReg .q .rcx (cpu.mem.readSize .q (cpu.regs.rsp + 24#64))).setRip (cpu.rip + 5#64) := by
  simp [loadConsumed, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.readMem, stackOperand, Ea.addr, Ea.offset, Regs.get]

theorem advanceInput_effect (cpu : Cpu) (live : cpu.ms = none) :
    step advanceInput cpu =
      let pointer := cpu.mem.readSize .q cpu.regs.rsp
      ((cpu.setFlags (Flags.add .q pointer cpu.regs.rcx cpu.flags)).writeMem .q cpu.regs.rsp
        (pointer + cpu.regs.rcx)).setRip (cpu.rip + 4#64) := by
  simp [advanceInput, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.readMem, Cpu.getReg, stackOperand, Ea.addr, Ea.offset, Regs.get, Flags.addResult]

theorem shrinkInput_effect (cpu : Cpu) (live : cpu.ms = none) :
    step shrinkInput cpu =
      let address := cpu.regs.rsp + 8#64
      let count := cpu.mem.readSize .q address
      ((cpu.setFlags (Flags.sub .q count cpu.regs.rcx cpu.flags)).writeMem .q address
        (count - cpu.regs.rcx)).setRip (cpu.rip + 5#64) := by
  simp [shrinkInput, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.readMem, Cpu.getReg, stackOperand, Ea.addr, Ea.offset, Regs.get, Flags.subResult]

theorem locateOutput_effect (cpu : Cpu) (live : cpu.ms = none) :
    step locateOutput cpu = (cpu.setReg .q .rdx (cpu.regs.rbx + 24#64)).setRip (cpu.rip + 4#64) := by
  simp [locateOutput, step, Cpu.stopped, live, Ea.offset, Regs.get]

theorem storeOutputBase_effect (cpu : Cpu) (live : cpu.ms = none) :
    step storeOutputBase cpu =
      (cpu.writeMem .q (cpu.regs.rsp + 16#64) cpu.regs.rdx).setRip (cpu.rip + 5#64) := by
  simp [storeOutputBase, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, stackOperand, Ea.addr, Ea.offset, Regs.get]

theorem storeOutputSize_effect (cpu : Cpu) (live : cpu.ms = none) :
    step storeOutputSize cpu =
      (cpu.writeMem .q (cpu.regs.rsp + 24#64) cpu.regs.rax).setRip (cpu.rip + 5#64) := by
  simp [storeOutputSize, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, stackOperand, Ea.addr, Ea.offset, Regs.get]

theorem setSourceSpan_effect (cpu : Cpu) (live : cpu.ms = none) :
    step setSourceSpan cpu = (cpu.setReg .q .rdi cpu.regs.rsp).setRip (cpu.rip + 3#64) := by
  simp [setSourceSpan, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Regs.get]

theorem setOutputSpan_effect (cpu : Cpu) (live : cpu.ms = none) :
    step setOutputSpan cpu = (cpu.setReg .q .rsi (cpu.regs.rsp + 16#64)).setRip (cpu.rip + 5#64) := by
  simp [setOutputSpan, step, Cpu.stopped, live, Ea.offset, Regs.get]

end Snappy.Uncompress.X86_64
