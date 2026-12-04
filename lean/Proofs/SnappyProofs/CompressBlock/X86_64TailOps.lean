import SnappyProofs.CompressBlock.X86_64TableSizing

namespace Snappy.CompressBlock.X86_64

open X86

/-- Registers untouched by the linked literal payload loops. -/
def payloadSaved (r : Regs) : Regs :=
  (((r.set .rax 0).set .rdx 0).set .r10 0).set .r11 0

def testTail : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
def exitTail : Instr := ⟨.jcc .e 18, 2⟩
def loadTail : Instr := ⟨.movx .zero .d .b .r11 (.mem {base := some .rdx}), 4⟩
def storeTail : Instr := ⟨.mov .b (.mem {base := some .r10}) (.reg .r11), 3⟩
def nextSourceTail : Instr := ⟨.un .inc .q (.reg .rdx), 3⟩
def nextDestTail : Instr := ⟨.un .inc .q (.reg .r10), 3⟩
def advanceTail : Instr := ⟨.un .dec .q (.reg .rax), 3⟩
def repeatTail : Instr := ⟨.jmp (.rel (-23)), 2⟩

set_option linter.unusedSimpArgs false in
theorem testTail_effect (s : Cpu) (live : s.ms = none) :
    let t := step testTail s
    t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧ t.rip = s.rip + 3#64 ∧
      t.flags.zf = decide (s.regs.rax = 0) := by
  simp [testTail, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.undefBit, Cpu.setRip, Regs.get, Flags.logic,
    Flags.fromResult, Value.isZero, Value.trunc_q, beq_iff_eq]
  exact Bool.eq_iff_iff.mpr (by simp)

set_option linter.unusedSimpArgs false in
theorem exitTail_eval (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 2#64 + 18#64) = true) :
    step exitTail s = tableAt s (if s.flags.zf then s.rip + 2#64 + 18#64 else s.rip + 2#64) := by
  cases zero : s.flags.zf <;> simp [exitTail, step, Cpu.stopped, live, Op.lockIllegal,
    Cc.eval, zero, Cpu.setRipChecked, Cpu.setRip, tableAt, target]

def loadTailState (s : Cpu) : Cpu :=
  { s with
    regs := s.regs.set .r11 ((s.mem.read s.regs.rdx).zeroExtend 64)
    rip := s.rip + 4#64 }

def storeTailState (s : Cpu) : Cpu :=
  { s with
    mem := s.mem.write s.regs.r10 (s.regs.r11.setWidth 8)
    rip := s.rip + 3#64 }

set_option linter.unusedSimpArgs false in
theorem loadTail_eval (s : Cpu) (live : s.ms = none) :
    step loadTail s = loadTailState s := by
  have truncByte (v : BitVec 8) (sz : Size) (wide : 8 ≤ sz.bits) :
      Value.trunc sz (v.zeroExtend 64) = v.zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [Value.trunc_getLsbD, BitVec.getLsbD_setWidth]
    by_cases inWidth : i < sz.bits
    · simp only [inWidth, decide_true, Bool.and_true]
    · have zero := BitVec.getLsbD_of_ge v i (by omega)
      simp [zero, inWidth]
  simp [loadTail, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.readMem, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Value.zext, Mem.readSize, Mem.readN, Size.bytes, Value.writeView, Regs.get, loadTailState,
    truncByte _ .d (by decide), truncByte _ .b (by decide)]

set_option linter.unusedSimpArgs false in
theorem storeTail_eval (s : Cpu) (live : s.ms = none) :
    step storeTail s = storeTailState s := by
  have same (v : Val) : (Value.trunc .b v).setWidth 8 = v.setWidth 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [Value.trunc_getLsbD, BitVec.getLsbD_setWidth, hi, Size.bits]
  simp [storeTail, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Mem.writeSize, Mem.writeN, Size.bytes,
    wellFormed2, Operand.isMem,
    Regs.get, storeTailState, same]

def incrementRegister (s : Cpu) (r : GPR) : Cpu :=
  { s with
    regs := s.regs.set r (s.regs.get r + 1)
    flags := Flags.inc .q (s.regs.get r) s.flags
    rip := s.rip + 3#64 }

def decrementTailState (s : Cpu) : Cpu :=
  { s with
    regs := s.regs.set .rax (s.regs.rax - 1)
    flags := Flags.dec .q s.regs.rax s.flags
    rip := s.rip + 3#64 }

set_option linter.unusedSimpArgs false in
theorem incRegister_eval (s : Cpu) (r : GPR) (live : s.ms = none) :
    step ⟨.un .inc .q (.reg r), 3⟩ s = incrementRegister s r := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setRip, Cpu.setFlags, Flags.addResult, Value.trunc_q, Value.writeView, incrementRegister]

set_option linter.unusedSimpArgs false in
theorem decrementTail_eval (s : Cpu) (live : s.ms = none) :
    step advanceTail s = decrementTailState s := by
  simp [advanceTail, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get, Flags.subResult, Value.trunc_q,
    Value.writeView, decrementTailState]

set_option linter.unusedSimpArgs false in
theorem repeatTail_eval (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 2#64 - 23#64) = true) :
    step repeatTail s = tableAt s (s.rip + 2#64 - 23#64) := by
  have negative : s.rip + 2#64 + 18446744073709551593#64 = s.rip + 2#64 - 23#64 := by bv_omega
  simp [repeatTail, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setRipChecked, negative,
    target, tableAt]

end Snappy.CompressBlock.X86_64
