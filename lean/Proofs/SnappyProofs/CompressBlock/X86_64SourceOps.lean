import SnappyProofs.CompressBlock.X86_64DataTrace
import SnappyProofs.CompressBlock.X86_64TailOps

namespace Snappy.CompressBlock.X86_64

open X86

def sourceAddress (index : GPR) : Ea := { base := some .r8, index := some index }

def sourceWord (s : Cpu) (size : Size) (index : GPR) : Val :=
  s.mem.readSize size (s.regs.r8 + s.regs.get index)

def loadSourceWord (index : GPR) : Instr :=
  ⟨.mov .d (.reg .rax) (.mem (sourceAddress index)), 4⟩

def loadSourceByte (index : GPR) : Instr :=
  ⟨.movx .zero .d .b .rax (.mem (sourceAddress index)), 5⟩

def compareSource (size : Size) (index : GPR) : Instr :=
  ⟨.bin .cmp size (.reg .rax) (.mem (sourceAddress index)), 4⟩

private theorem sourceAddress_linear (s : Cpu) (index : GPR) (next : Val) :
    (sourceAddress index).addr s next = s.regs.r8 + s.regs.get index := by
  simp only [sourceAddress, Ea.addr, Ea.offset, Scale.toVal, Bool.false_eq_true, ↓reduceIte]
  change s.regs.r8 + s.regs.get index * 1#64 + 0#64 = _
  rw [BitVec.mul_one, BitVec.add_zero]

theorem loadSourceWord_observed {site : Site} {s t : Cpu} (index : GPR)
    (encoded : site.instruction = loadSourceWord index) :
    DataTrace (ContainsByte (s.regs.r8 + s.regs.get index) 4) (fun _ => False) (site.observation s t) := by
  apply DataTrace.observation
  unfold Site.dataAccesses
  rw [encoded]
  apply DataTrace.single
  intro i hi
  change ContainsByte _ _ ((sourceAddress index).addr s _ + _)
  rw [sourceAddress_linear]
  exact ⟨i, hi, rfl⟩

theorem loadSourceByte_observed {site : Site} {s t : Cpu} (index : GPR)
    (encoded : site.instruction = loadSourceByte index) :
    DataTrace (ContainsByte (s.regs.r8 + s.regs.get index) 1) (fun _ => False) (site.observation s t) := by
  apply DataTrace.observation
  unfold Site.dataAccesses
  rw [encoded]
  apply DataTrace.single
  intro i hi
  change ContainsByte _ _ ((sourceAddress index).addr s _ + _)
  rw [sourceAddress_linear]
  exact ⟨i, hi, rfl⟩

theorem compareSource_observed {site : Site} {s t : Cpu} (size : Size) (index : GPR)
    (encoded : site.instruction = compareSource size index) :
    DataTrace (ContainsByte (s.regs.r8 + s.regs.get index) size.bytes) (fun _ => False) (site.observation s t) := by
  apply DataTrace.observation
  unfold Site.dataAccesses
  rw [encoded]
  apply DataTrace.single
  intro i hi
  change ContainsByte _ _ ((sourceAddress index).addr s _ + _)
  rw [sourceAddress_linear]
  exact ⟨i, hi, rfl⟩

def sourceLoaded (s : Cpu) (value : Val) (width : Nat) : Cpu :=
  { s with
    regs := s.regs.set .rax (Value.writeView .d s.regs.rax value)
    rip := s.rip + BitVec.ofNat 64 width }

def sourceCompared (s : Cpu) (size : Size) (index : GPR) : Cpu :=
  { s with
    flags := Flags.sub size (Value.trunc size s.regs.rax) (sourceWord s size index) s.flags
    rip := s.rip + 4#64 }

set_option linter.unusedSimpArgs false in
theorem loadSourceWord_eval (s : Cpu) (index : GPR) (live : s.ms = none) :
    step (loadSourceWord index) s = sourceLoaded s (sourceWord s .d index) 4 := by
  simp [loadSourceWord, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset,
    sourceAddress, sourceWord, sourceLoaded, Regs.get, Scale.toVal]

set_option linter.unusedSimpArgs false in
theorem loadSourceByte_eval (s : Cpu) (index : GPR) (live : s.ms = none) :
    step (loadSourceByte index) s = sourceLoaded s (Value.zext .b (sourceWord s .b index)) 5 := by
  simp [loadSourceByte, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.readMem,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, sourceAddress, sourceWord, sourceLoaded, Regs.get, Scale.toVal]

set_option linter.unusedSimpArgs false in
theorem compareSource_eval (s : Cpu) (size : Size) (index : GPR) (live : s.ms = none) :
    step (compareSource size index) s = sourceCompared s size index := by
  simp [compareSource, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, sourceAddress, sourceWord,
    sourceCompared, Regs.get, Scale.toVal]

set_option linter.unusedSimpArgs false in
/-- Taken precisely when the preceding comparison reported a mismatch. -/
theorem mismatch_eval (s : Cpu) (jump : Val) (live : s.ms = none)
    (target : canonical (s.rip + 2#64 + jump) = true) :
    step ⟨.jcc .ne jump, 2⟩ s = tableAt s (if s.flags.zf then s.rip + 2#64 else s.rip + 2#64 + jump) := by
  cases zero : s.flags.zf <;> simp [step, Cpu.stopped, live, Op.lockIllegal, Cc.eval, zero,
    Cpu.setRipChecked, Cpu.setRip, target, tableAt]

end Snappy.CompressBlock.X86_64
