import SnappyProofs.Uncompress.X86_64Spans

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.GetUncompressedLength.X86_64 (freeFrame restoreRBX returnCaller)

def loadResult : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩
def publishOffset : Instr := ⟨.mov .q (.mem {base := some .rbx, disp := 8}) (.imm 24), 8⟩
def publishSize : Instr := ⟨.mov .q (.mem {base := some .rbx, disp := 16}) (.reg .rax), 4⟩
def clearStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def jumpToRestore : Instr := ⟨.jmp (.rel 5), 2⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem checked_finish :
    CheckedSite 111 loadResult ∧ CheckedSite 116 publishOffset ∧ CheckedSite 124 publishSize ∧
    CheckedSite 128 clearStatus ∧ CheckedSite 130 jumpToRestore ∧
    CheckedSite 137 freeFrame ∧ CheckedSite 141 restoreRBX ∧ CheckedSite 142 returnCaller := by
  decide +kernel

def published (cpu : Cpu) : Cpu :=
  let count := step loadResult cpu
  let offset := step publishOffset count
  let size := step publishSize offset
  step jumpToRestore (step clearStatus size)

def restored (cpu : Cpu) : Cpu :=
  step returnCaller (step restoreRBX (step freeFrame cpu))

set_option maxHeartbeats 1500000 in
theorem publication_effect (cpu : Cpu) (live : cpu.ms = none)
    (jump : canonical (cpu.rip + 26#64) = true) :
    let result := published cpu
    result.ms = none ∧ result.rip = cpu.rip + 26#64 ∧ result.regs.rax = 0#64 ∧
    result.regs.rbx = cpu.regs.rbx ∧ result.regs.rsp = cpu.regs.rsp ∧
    result.mem = (cpu.mem.writeSize .q (cpu.regs.rbx + 8#64) 24#64).writeSize .q
      (cpu.regs.rbx + 16#64) (cpu.mem.readSize .q (cpu.regs.rsp + 24#64)) := by
  simp [published, loadResult, publishOffset, publishSize, clearStatus, jumpToRestore,
    step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.readMem, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setRipChecked, Cpu.setFlags,
    Cpu.undefBit, Regs.get, Regs.set, Ea.addr, Ea.offset, Value.writeView, BitVec.add_assoc,
    jump]

set_option maxHeartbeats 1500000 in
theorem restoration_effect (cpu : Cpu) (live : cpu.ms = none)
    (returnValid : canonical (cpu.mem.readSize .q (cpu.regs.rsp + 40#64)) = true) :
    let result := restored cpu
    result.ms = none ∧ result.rip = cpu.mem.readSize .q (cpu.regs.rsp + 40#64) ∧
    result.regs.rsp = cpu.regs.rsp + 48#64 ∧
    result.regs.rbx = cpu.mem.readSize .q (cpu.regs.rsp + 32#64) ∧
    result.regs.rax = cpu.regs.rax ∧ result.mem = cpu.mem := by
  simp [restored, freeFrame, restoreRBX, returnCaller, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg, Cpu.setReg,
    Cpu.setRip, Cpu.setFlags, Cpu.popValue, Flags.addResult, Regs.get, Regs.set, Value.writeView,
    Size.bytes, BitVec.add_assoc, show (32#64) + 8#64 = 40#64 by decide +kernel,
    returnValid]

end Snappy.Uncompress.X86_64
