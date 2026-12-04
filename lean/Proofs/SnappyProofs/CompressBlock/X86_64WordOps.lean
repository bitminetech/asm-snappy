import SnappyProofs.CompressBlock.X86_64TailOps
import SnappyProofs.CompressBlock.X86_64LoadInput

namespace Snappy.CompressBlock.X86_64

open X86

def testWordCopy : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 8), 4⟩
def skipToTail : Instr := ⟨.jcc .b 20, 2⟩
def loadCopyWord : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .rdx}), 3⟩
def storeCopyWord : Instr := ⟨.mov .q (.mem {base := some .r10}) (.reg .r11), 3⟩
def advanceSourceWord : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 8), 4⟩
def advanceDestWord : Instr := ⟨.bin .add .q (.reg .r10) (.imm 8), 4⟩
def decrementWords : Instr := ⟨.bin .sub .q (.reg .rax) (.imm 8), 4⟩
def repeatWords : Instr := ⟨.jmp (.rel (-26)), 2⟩

set_option linter.unusedSimpArgs false in
theorem skipToTail_eval (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 2#64 + 20#64) = true) :
    step skipToTail s = tableAt s (if s.flags.cf then s.rip + 2#64 + 20#64 else s.rip + 2#64) := by
  cases carry : s.flags.cf <;> simp [skipToTail, step, Cpu.stopped, live, Op.lockIllegal,
    Cc.eval, carry, Cpu.setRipChecked, Cpu.setRip, tableAt, target]

def storeWord (s : Cpu) : Cpu :=
  { s with
    mem := s.mem.writeSize .q s.regs.r10 s.regs.r11
    rip := s.rip + 3#64 }

set_option linter.unusedSimpArgs false in
theorem storeWord_eval (s : Cpu) (live : s.ms = none) :
    step storeCopyWord s = storeWord s := by
  simp [storeCopyWord, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Value.trunc_q, wellFormed2, Operand.isMem,
    Regs.get, storeWord]

def advanceWord (s : Cpu) (r : GPR) : Cpu :=
  { s with
    regs := s.regs.set r (s.regs.get r + 8#64)
    flags := Flags.add .q (s.regs.get r) 8 s.flags
    rip := s.rip + 4#64 }

def reduceWords (s : Cpu) : Cpu :=
  { s with
    regs := s.regs.set .rax (s.regs.rax - 8#64)
    flags := Flags.sub .q s.regs.rax 8 s.flags
    rip := s.rip + 4#64 }

set_option linter.unusedSimpArgs false in
theorem advanceWord_eval (s : Cpu) (r : GPR) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg r) (.imm 8), 4⟩ s = advanceWord s r := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get,
    Flags.addResult, Value.trunc_q, Value.writeView, advanceWord]

set_option linter.unusedSimpArgs false in
theorem reduceWords_eval (s : Cpu) (live : s.ms = none) :
    step decrementWords s = reduceWords s := by
  simp [decrementWords, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get, Flags.subResult,
    Value.trunc_q, Value.writeView, reduceWords]

set_option linter.unusedSimpArgs false in
theorem repeatWords_eval (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 2#64 - 26#64) = true) :
    step repeatWords s = tableAt s (s.rip + 2#64 - 26#64) := by
  have negative : s.rip + 2#64 + 18446744073709551590#64 = s.rip + 2#64 - 26#64 := by bv_omega
  simp [repeatWords, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setRipChecked, negative,
    target, tableAt]

end Snappy.CompressBlock.X86_64
