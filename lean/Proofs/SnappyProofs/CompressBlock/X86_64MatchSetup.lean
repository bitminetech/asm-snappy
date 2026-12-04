import SnappyProofs.CompressBlock.X86_64RegisterOps

namespace Snappy.CompressBlock.X86_64

open X86

def addImmediate (s : Cpu) (r : GPR) (value : Val) (length : Nat) : Cpu :=
  { s with
    regs := s.regs.set r (s.regs.get r + value)
    flags := Flags.add .q (s.regs.get r) value s.flags
    rip := s.rip + BitVec.ofNat 64 length }

set_option linter.unusedSimpArgs false in
theorem addImmediate_eval (s : Cpu) (r : GPR) (value : Val) (length : Nat) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg r) (.imm value), length⟩ s = addImmediate s r value length := by
  simp [addImmediate, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Value.trunc_q, Flags.addResult]

def leaPlain (s : Cpu) (dest source : GPR) (delta : Val) (length : Nat) : Cpu :=
  { s with
    regs := s.regs.set dest (s.regs.get source + delta)
    rip := s.rip + BitVec.ofNat 64 length }

set_option linter.unusedSimpArgs false in
theorem leaPlain_eval (s : Cpu) (dest source : GPR) (delta : Val) (length : Nat) (live : s.ms = none) :
    step ⟨.lea .q dest {base := some source, disp := delta}, length⟩ s = leaPlain s dest source delta length := by
  simp [leaPlain, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset,
    Value.writeView, Value.trunc_q]

/-- The matched four-byte word is skipped on both positions before
the bounded byte extension begins. -/
theorem start_match_extension {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 311#64) (live : s.ms = none) :
    ∃ t trace, Prefix base s t 3 trace ∧ t.rip = base + 322#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = ((s.regs.set .r11 s.regs.r14).set .r14 (s.regs.r14 + 4)).set .rdx (s.regs.rdi + 4) ∧ DataTrace (fun _ => False) (fun _ => False) trace := by
  let first : Site := ⟨311, [0x4d, 0x89, 0xf3], ⟨.mov .q (.reg .r11) (.reg .r14), 3⟩⟩
  let second : Site := ⟨314, [0x49, 0x83, 0xc6, 4], ⟨.bin .add .q (.reg .r14) (.imm 4), 4⟩⟩
  let third : Site := ⟨318, [0x48, 0x8d, 0x57, 4], ⟨.lea .q .rdx {base := some .rdi, disp := 4}, 4⟩⟩
  let a := moveRegister s .r11 .r14 3
  let b := addImmediate a .r14 4 4
  let t := leaPlain b .rdx .rdi 4 4
  have i0 : siteAt first.offset = some first := by decide +kernel
  have i1 : siteAt second.offset = some second := by decide +kernel
  have i2 : siteAt third.offset = some third := by decide +kernel
  have aPC : a.rip = base + 314#64 := by change s.rip + 3#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have bPC : b.rip = base + 318#64 := by change a.rip + 4#64 = _; rw [aPC, BitVec.add_assoc]; rfl
  have tPC : t.rip = base + 322#64 := by change b.rip + 4#64 = _; rw [bPC, BitVec.add_assoc]; rfl
  have p0 := prefix_endpoint (s := s) (m := a) (site := first) i0 image pc (by decide)
    live live (moveRegister_eval s .r11 .r14 3 live) (by intro bad; cases bad)
  have p1 := prefix_endpoint (s := a) (m := b) (site := second) i1 image aPC (by decide)
    live live (addImmediate_eval a .r14 4 4 live) (by intro bad; cases bad)
  have p2 := prefix_endpoint (s := b) (m := t) (site := third) i2 image bPC (by decide)
    live live (leaPlain_eval b .rdx .rdi 4 4 live) (by intro bad; cases bad)
  exact ⟨t, _, p0.append (p1.append p2), tPC, live, rfl, rfl,
    (DataTrace.observation (DataTrace.empty _ _)).append
      ((DataTrace.observation (DataTrace.empty _ _)).append (DataTrace.observation (DataTrace.empty _ _)))⟩

end Snappy.CompressBlock.X86_64
