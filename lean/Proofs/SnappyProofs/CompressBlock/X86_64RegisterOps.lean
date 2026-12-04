import SnappyProofs.CompressBlock.X86_64TableSizing

namespace Snappy.CompressBlock.X86_64

open X86

def moveRegister (s : Cpu) (dest source : GPR) (length : Nat) : Cpu :=
  { s with
    regs := s.regs.set dest (s.regs.get source)
    rip := s.rip + BitVec.ofNat 64 length }

def subtractRegister (s : Cpu) (dest : GPR) (value : Val) (length : Nat) : Cpu :=
  { s with
    regs := s.regs.set dest (s.regs.get dest - value)
    flags := Flags.sub .q (s.regs.get dest) value s.flags
    rip := s.rip + BitVec.ofNat 64 length }

set_option linter.unusedSimpArgs false in
theorem moveRegister_eval (s : Cpu) (dest source : GPR) (length : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg dest) (.reg source), length⟩ s = moveRegister s dest source length := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get, Value.trunc_q, Value.writeView, moveRegister]

set_option linter.unusedSimpArgs false in
theorem subtractReg_eval (s : Cpu) (dest source : GPR) (length : Nat) (live : s.ms = none) :
    step ⟨.bin .sub .q (.reg dest) (.reg source), length⟩ s =
      subtractRegister s dest (s.regs.get source) length := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get, Value.trunc_q, Value.writeView,
    Flags.subResult, subtractRegister]

set_option linter.unusedSimpArgs false in
theorem subtractImm_eval (s : Cpu) (dest : GPR) (value : Val) (length : Nat) (live : s.ms = none) :
    step ⟨.bin .sub .q (.reg dest) (.imm value), length⟩ s = subtractRegister s dest value length := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get, Value.trunc_q, Value.writeView,
    Flags.subResult, subtractRegister]

set_option linter.unusedSimpArgs false in
theorem directJump_eval (s : Cpu) (jump : Val) (length : Nat) (live : s.ms = none)
    (target : canonical (s.rip + BitVec.ofNat 64 length + jump) = true) :
    step ⟨.jmp (.rel jump), length⟩ s = tableAt s (s.rip + BitVec.ofNat 64 length + jump) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setRipChecked, target, tableAt]

/-- The linked copy emitter receives the matched run length and the
backward distance computed from the two source positions. -/
theorem matched_copy_extent {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 346#64) (live : s.ms = none) :
    ∃ t trace, Prefix base s t 3 trace ∧ t.rip = base + 355#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = (s.regs.set .rax (s.regs.r14 - s.regs.r11)).set .r11 (s.regs.r11 - s.regs.rdi) ∧ DataTrace (fun _ => False) (fun _ => False) trace := by
  let move : Site := ⟨346, [0x4c, 0x89, 0xf0], ⟨.mov .q (.reg .rax) (.reg .r14), 3⟩⟩
  let len : Site := ⟨349, [0x4c, 0x29, 0xd8], ⟨.bin .sub .q (.reg .rax) (.reg .r11), 3⟩⟩
  let dist : Site := ⟨352, [0x49, 0x29, 0xfb], ⟨.bin .sub .q (.reg .r11) (.reg .rdi), 3⟩⟩
  let a := moveRegister s .rax .r14 3
  let b := subtractRegister a .rax s.regs.r11 3
  let t := subtractRegister b .r11 s.regs.rdi 3
  have i0 : siteAt move.offset = some move := by decide +kernel
  have i1 : siteAt len.offset = some len := by decide +kernel
  have i2 : siteAt dist.offset = some dist := by decide +kernel
  have aPC : a.rip = base + 349#64 := by change s.rip + 3#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have bPC : b.rip = base + 352#64 := by change a.rip + 3#64 = _; rw [aPC, BitVec.add_assoc]; rfl
  have tPC : t.rip = base + 355#64 := by change b.rip + 3#64 = _; rw [bPC, BitVec.add_assoc]; rfl
  have p0 := prefix_endpoint (s := s) (m := a) (site := move) i0 image pc
    (by decide) live live (moveRegister_eval s .rax .r14 3 live) (by intro bad; cases bad)
  have p1 := prefix_endpoint (s := a) (m := b) (site := len) i1 image aPC
    (by decide) live live (subtractReg_eval a .rax .r11 3 live) (by intro bad; cases bad)
  have p2 := prefix_endpoint (s := b) (m := t) (site := dist) i2 image bPC
    (by decide) live live (subtractReg_eval b .r11 .rdi 3 live) (by intro bad; cases bad)
  exact ⟨t, _, p0.append (p1.append p2), tPC, live, rfl, rfl,
    (DataTrace.observation (DataTrace.empty _ _)).append
      ((DataTrace.observation (DataTrace.empty _ _)).append (DataTrace.observation (DataTrace.empty _ _)))⟩

end Snappy.CompressBlock.X86_64
