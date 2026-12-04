import SnappyProofs.CompressBlock.X86_64RehashInput
import SnappyProofs.CompressBlock.X86_64SearchInit
import SnappyProofs.CompressBlock.X86_64TailOps

namespace Snappy.CompressBlock.X86_64

open X86

def advanceWindow : Instr := wordShift .shr .rdx 8

set_option maxRecDepth 32768 in
theorem shift_refresh_window {s : Cpu} {base : Val} {offset : Nat}
    (known : offset = 512 ∨ offset = 545) (image : ImageLoaded base s.mem)
    (pc : s.rip = base + BitVec.ofNat 64 offset) (live : s.ms = none) :
    ∃ t trace, Prefix base s t 1 trace ∧ t.rip = base + BitVec.ofNat 64 (offset + 4) ∧ t.ms = none ∧
      t.mem = s.mem ∧ t.regs = s.regs.set .rdx (s.regs.rdx >>> (8 : Nat)) ∧
      DataTrace (fun _ => False) (fun _ => False) trace := by
  let site : Site := ⟨offset, [0x48, 0xc1, 0xea, 8], advanceWindow⟩
  have linked : siteAt site.offset = some site := by
    rcases known with rfl | rfl <;> decide +kernel
  have room : offset < 2 ^ 64 := by rcases known with rfl | rfl <;> decide
  let t := step advanceWindow s
  obtain ⟨r, m, l, p⟩ := shiftRight_tag s .rdx 8 (by decide) live
  have one := prefix_endpoint (s := s) (m := t) (site := site) linked image pc room live l rfl
    (by intro impossible; cases impossible)
  refine ⟨t, _, one, ?_, l, m, r, DataTrace.observation (DataTrace.empty _ _)⟩
  change (step (wordShift .shr .rdx 8) s).rip = _
  rw [p, pc, BitVec.add_assoc]
  change base + (BitVec.ofNat 64 offset + BitVec.ofNat 64 4) = _
  rw [BitVec.ofNat_add_ofNat]

def compareRefreshedInstr : Instr :=
  ⟨.bin .cmp .d (.reg .rdx) (.mem (sourceAddress .rdi)), 4⟩

def compareRefreshed (s : Cpu) : Cpu :=
  { s with
    flags := Flags.sub .d (Value.trunc .d s.regs.rdx) (sourceWord s .d .rdi) s.flags
    rip := s.rip + 4#64 }

set_option linter.unusedSimpArgs false in
private theorem compareRefreshed_eval (s : Cpu) (live : s.ms = none) :
    step compareRefreshedInstr s = compareRefreshed s := by
  simp [compareRefreshedInstr, compareRefreshed, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Ea.addr, Ea.offset,
    sourceAddress, sourceWord, Scale.toVal, Regs.get]

private theorem compareRefreshed_zf (s : Cpu) :
    (compareRefreshed s).flags.zf =
      decide (Value.trunc .d s.regs.rdx = Value.trunc .d (sourceWord s .d .rdi)) := by
  simp only [compareRefreshed, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc_trunc]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq, compareWidth_eq, Value.trunc_trunc]

set_option linter.unusedSimpArgs false in
private theorem equalRefresh_eval (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 6#64 + 18446744073709551382#64) = true) :
    step ⟨.jcc .e 18446744073709551382#64, 6⟩ s =
      tableAt s (if s.flags.zf then s.rip + 6#64 + 18446744073709551382#64 else s.rip + 6#64) := by
  cases zero : s.flags.zf <;> simp [step, Cpu.stopped, live, Op.lockIllegal, Cc.eval,
    Cpu.setRipChecked, Cpu.setRip, zero, target, tableAt]

set_option maxRecDepth 32768 in
/-- The refresh resumes directly at match extension when the four-byte
window agrees with the saved predecessor. -/
theorem compare_refreshed_word {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 535#64) (live : s.ms = none) (canonicalMatch : canonical (base + 311#64) = true) :
    ∃ t trace, Prefix base s t 2 trace ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = (base + if Value.trunc .d s.regs.rdx = Value.trunc .d (sourceWord s .d .rdi)
        then 311#64 else 545#64) ∧
      DataTrace (ContainsByte (s.regs.r8 + s.regs.rdi) 4) (fun _ => False) trace := by
  let cmp : Site := ⟨535, [0x41, 0x3b, 0x14, 0x38], compareRefreshedInstr⟩
  let jump : Site := ⟨539, [0x0f, 0x84, 0x16, 0xff, 0xff, 0xff], ⟨.jcc .e 18446744073709551382#64, 6⟩⟩
  let a := compareRefreshed s
  let t := tableAt a (base + if Value.trunc .d s.regs.rdx = Value.trunc .d (sourceWord s .d .rdi)
    then 311#64 else 545#64)
  have i0 : siteAt cmp.offset = some cmp := by decide +kernel
  have i1 : siteAt jump.offset = some jump := by decide +kernel
  have aPC : a.rip = base + 539#64 := by change s.rip + 4#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have dest : a.rip + 6#64 + 18446744073709551382#64 = base + 311#64 := by
    rw [aPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have canon : canonical (a.rip + 6#64 + 18446744073709551382#64) = true := by rwa [dest]
  have eval : step jump.instruction a = t := by
    change step ⟨.jcc .e 18446744073709551382#64, 6⟩ a = _
    rw [equalRefresh_eval a live canon, dest, aPC, BitVec.add_assoc]
    have flag := compareRefreshed_zf s
    change a.flags.zf = _ at flag
    rw [flag]
    by_cases matched : Value.trunc .d s.regs.rdx = Value.trunc .d (sourceWord s .d .rdi) <;> simp [matched, t]
  have p0 := prefix_endpoint (s := s) (m := a) (site := cmp) i0 image pc (by decide)
    live live (compareRefreshed_eval s live) (by intro bad; cases bad)
  have p1 := prefix_endpoint (s := a) (m := t) (site := jump) i1 image aPC (by decide)
    live live eval (by intro bad; cases bad)
  refine ⟨t, _, p0.append p1, live, rfl, rfl, rfl, ?_⟩
  apply DataTrace.append
  · apply DataTrace.observation
    apply DataTrace.single
    intro i hi
    simp only [Ea.addr, Ea.offset, Regs.get, Scale.toVal]
    change ContainsByte (s.regs.r8 + s.regs.rdi) 4
      (s.regs.r8 + s.regs.rdi * 1#64 + 0#64 + BitVec.ofNat 64 i)
    rw [BitVec.mul_one, BitVec.add_zero]
    exact ⟨i, hi, rfl⟩
  · exact DataTrace.observation (DataTrace.empty _ _)

set_option maxRecDepth 32768 in
theorem restart_after_refresh {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 559#64) (live : s.ms = none)
    (canonicalRestart : canonical (base + 121#64) = true) :
    ∃ t trace, Prefix base s t 3 trace ∧ t.rip = base + 121#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = (s.regs.set .r15 (Value.trunc .d s.regs.rax)).set .r14 (s.regs.r14 + 1) ∧
      DataTrace (fun _ => False) (fun _ => False) trace := by
  let save : Site := ⟨559, [0x41, 0x89, 0xc7], ⟨.mov .d (.reg .r15) (.reg .rax), 3⟩⟩
  let bump : Site := ⟨562, [0x49, 0xff, 0xc6], ⟨.un .inc .q (.reg .r14), 3⟩⟩
  let jump : Site := ⟨565, [0xe9, 0x3f, 0xfe, 0xff, 0xff], ⟨.jmp (.rel 18446744073709551167#64), 5⟩⟩
  let a := seedHash s
  let b := incrementRegister a .r14
  let t := tableAt b (base + 121#64)
  have i0 : siteAt save.offset = some save := by decide +kernel
  have i1 : siteAt bump.offset = some bump := by decide +kernel
  have i2 : siteAt jump.offset = some jump := by decide +kernel
  have aPC : a.rip = base + 562#64 := by change s.rip + 3#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have bPC : b.rip = base + 565#64 := by change a.rip + 3#64 = _; rw [aPC, BitVec.add_assoc]; rfl
  have dest : b.rip + BitVec.ofNat 64 5 + 18446744073709551167#64 = base + 121#64 := by
    rw [bPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have canon : canonical (b.rip + BitVec.ofNat 64 5 + 18446744073709551167#64) = true := by rwa [dest]
  have eval : step jump.instruction b = t := by
    change step ⟨.jmp (.rel 18446744073709551167#64), 5⟩ b = _
    rw [directJump_eval b 18446744073709551167#64 5 live canon, dest]
  have p0 := prefix_endpoint (s := s) (m := a) (site := save) i0 image pc (by decide)
    live live (seedHash_eval s live) (by intro bad; cases bad)
  have p1 := prefix_endpoint (s := a) (m := b) (site := bump) i1 image aPC (by decide)
    live live (incRegister_eval a .r14 live) (by intro bad; cases bad)
  have p2 := prefix_endpoint (s := b) (m := t) (site := jump) i2 image bPC (by decide)
    live live eval (by intro bad; cases bad)
  exact ⟨t, _, p0.append (p1.append p2), rfl, live, rfl, rfl,
    (DataTrace.observation (DataTrace.empty _ _)).append
      ((DataTrace.observation (DataTrace.empty _ _)).append (DataTrace.observation (DataTrace.empty _ _)))⟩

end Snappy.CompressBlock.X86_64
