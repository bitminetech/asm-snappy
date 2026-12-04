import SnappyProofs.CompressBlock.X86_64DataTrace
import SnappyProofs.CompressBlock.X86_64RegisterOps

namespace Snappy.CompressBlock.X86_64

open X86

private def skipShiftInstr : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 5), 4⟩

set_option linter.unusedSimpArgs false in
private theorem skipShift_effect (s : Cpu) (live : s.ms = none) :
    let t := step skipShiftInstr s
    t.regs = s.regs.set .rax (s.regs.rax >>> (5 : Nat)) ∧
      t.mem = s.mem ∧ t.ms = none ∧ t.rip = s.rip + 4#64 := by
  simp [skipShiftInstr, step, Cpu.stopped, live, Op.lockIllegal, Flags.shiftCount, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Regs.get, Regs.set, Value.trunc_q, Value.writeView]

private def nextProbe (s : Cpu) : Cpu :=
  { s with
    regs := s.regs.set .rbp (s.regs.r14 + s.regs.rax)
    rip := s.rip + 4#64 }

private def increaseSkip (s : Cpu) : Cpu :=
  { s with
    regs := s.regs.set .rbx (s.regs.rbx + s.regs.rax)
    flags := Flags.add .q s.regs.rbx s.regs.rax s.flags
    rip := s.rip + 3#64 }

set_option linter.unusedSimpArgs false in
private theorem nextProbe_eval (s : Cpu) (live : s.ms = none) :
    step ⟨.lea .q .rbp {base := some .r14, index := some .rax}, 4⟩ s = nextProbe s := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Ea.offset, Scale.toVal, Cpu.setReg, Cpu.setRip,
    Regs.get, Value.writeView, Value.trunc_q, nextProbe]

set_option linter.unusedSimpArgs false in
private theorem increaseSkip_eval (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rbx) (.reg .rax), 3⟩ s = increaseSkip s := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get,
    Flags.addResult, Value.trunc_q, Value.writeView, increaseSkip]

private theorem cmpEqual (a b : Val) (flags : Flags) : (Flags.sub .q a b flags).zf = decide (a = b) := by
  simp only [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have same := congrArg (· + b) h
    rw [BitVec.sub_add_cancel] at same
    change a = 0#64 + b at same
    rw [BitVec.zero_add] at same
    exact same
  · rintro rfl
    exact BitVec.sub_self _

private theorem aboveCompare (a b : Val) (flags : Flags) :
    Cc.a.eval (Flags.sub .q a b flags) = decide (b.toNat < a.toNat) := by
  have below : (Flags.sub .q a b flags).cf = decide (a.toNat < b.toNat) := by
    simp only [Flags.sub, Flags.subCF, Value.uval, Value.trunc_q]
  simp only [Cc.eval, below, cmpEqual]
  by_cases smaller : a.toNat < b.toNat
  · simp [smaller, Nat.not_lt_of_ge (Nat.le_of_lt smaller)]
  · by_cases equal : a = b
    · subst b
      simp
    · have larger : b.toNat < a.toNat := by
        have other : a.toNat ≠ b.toNat := fun h => equal (BitVec.eq_of_toNat_eq h)
        omega
      simp [smaller, equal, larger]

set_option linter.unusedSimpArgs false in
private theorem above_eval (s : Cpu) (disp : Val) (len : Nat) (live : s.ms = none)
    (canonicalTarget : canonical (s.rip + BitVec.ofNat 64 len + disp) = true) :
    step ⟨.jcc .a disp, len⟩ s = tableAt s
      (s.rip + BitVec.ofNat 64 len + if Cc.a.eval s.flags then disp else 0) := by
  cases condition : Cc.a.eval s.flags <;> simp [step, Cpu.stopped, live, Op.lockIllegal, condition,
    Cpu.setRipChecked, Cpu.setRip, canonicalTarget, tableAt]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
/-- The exact scan scheduler advances the candidate position by the
current skip count divided by 32, and checks the source safety limit. -/
theorem advance_probe {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + 129#64)
    (target : canonical (base + 570#64) = true) :
    let advance := s.regs.rbx >>> (5 : Nat)
    let next := s.regs.rbp + advance
    ∃ t trace, Prefix base s t 7 trace ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs.r14 = s.regs.rbp ∧ t.regs.rbp = next ∧ t.regs.rbx = s.regs.rbx + advance ∧
      t.regs.r15 = s.regs.r15 ∧ t.regs.r12 = s.regs.r12 ∧
      t.rip = base + (if s.regs.r12.toNat < next.toNat then 570#64 else 155#64) ∧
      t.regs = (((s.regs.set .r14 s.regs.rbp).set .rax advance).set .rbp next).set .rbx (s.regs.rbx + advance) ∧
      DataTrace (fun _ => False) (fun _ => False) trace := by
  let site0 : Site := ⟨129, [0x49, 0x89, 0xee], ⟨.mov .q (.reg .r14) (.reg .rbp), 3⟩⟩
  let site1 : Site := ⟨132, [0x48, 0x89, 0xd8], ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩⟩
  let site2 : Site := ⟨135, [0x48, 0xc1, 0xe8, 5], skipShiftInstr⟩
  let site3 : Site := ⟨139, [0x49, 0x8d, 0x2c, 0x06], ⟨.lea .q .rbp {base := some .r14, index := some .rax}, 4⟩⟩
  let site4 : Site := ⟨143, [0x48, 0x01, 0xc3], ⟨.bin .add .q (.reg .rbx) (.reg .rax), 3⟩⟩
  let site5 : Site := ⟨146, [0x4c, 0x39, 0xe5], ⟨.bin .cmp .q (.reg .rbp) (.reg .r12), 3⟩⟩
  let site6 : Site := ⟨149, [0x0f, 0x87, 0x9f, 0x01, 0, 0], ⟨.jcc .a 415, 6⟩⟩
  let a := moveRegister s .r14 .rbp 3
  let b := moveRegister a .rax .rbx 3
  let c := step skipShiftInstr b
  let d := nextProbe c
  let e := increaseSkip d
  let f := sizeCompareImm e .rbp e.regs.r12 3
  let t := tableAt f (base + if s.regs.r12.toNat < (s.regs.rbp + (s.regs.rbx >>> (5 : Nat))).toNat then 570 else 155)
  have i0 : siteAt site0.offset = some site0 := by decide +kernel
  have i1 : siteAt site1.offset = some site1 := by decide +kernel
  have i2 : siteAt site2.offset = some site2 := by decide +kernel
  have i3 : siteAt site3.offset = some site3 := by decide +kernel
  have i4 : siteAt site4.offset = some site4 := by decide +kernel
  have i5 : siteAt site5.offset = some site5 := by decide +kernel
  have i6 : siteAt site6.offset = some site6 := by decide +kernel
  obtain ⟨cRegs, cMem, cRun, cPC⟩ := skipShift_effect b live
  have aPC : a.rip = base + 132#64 := by change s.rip + 3#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have bPC : b.rip = base + 135#64 := by change a.rip + 3#64 = _; rw [aPC, BitVec.add_assoc]; rfl
  have cAt : c.rip = base + 139#64 := by rw [cPC, bPC, BitVec.add_assoc]; rfl
  have dPC : d.rip = base + 143#64 := by change c.rip + 4#64 = _; rw [cAt, BitVec.add_assoc]; rfl
  have ePC : e.rip = base + 146#64 := by change d.rip + 3#64 = _; rw [dPC, BitVec.add_assoc]; rfl
  have fPC : f.rip = base + 149#64 := by change e.rip + 3#64 = _; rw [ePC, BitVec.add_assoc]; rfl
  have safe : ImageLoaded base c.mem := by rw [cMem]; exact image
  have destination : f.rip + 6#64 + 415#64 = base + 570#64 := by rw [fPC, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have test : Cc.a.eval f.flags =
      decide (s.regs.r12.toNat < (s.regs.rbp + (s.regs.rbx >>> (5 : Nat))).toNat) := by
    change Cc.a.eval (Flags.sub .q (e.regs.get .rbp) e.regs.r12 e.flags) = _
    rw [aboveCompare]
    change decide (c.regs.r12.toNat < (c.regs.r14 + c.regs.rax).toNat) = _
    rw [cRegs]
    rfl
  have branched : step site6.instruction f = t := by
    change step ⟨.jcc .a 415, 6⟩ f = _
    rw [above_eval f 415 6 cRun (by change canonical (f.rip + 6#64 + 415#64) = true; rwa [destination]), test, fPC, BitVec.add_assoc, BitVec.add_assoc]
    by_cases ended : s.regs.r12.toNat < (s.regs.rbp + (s.regs.rbx >>> (5 : Nat))).toNat <;>
      simp only [ended, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, t] <;> rfl
  have p0 := prefix_endpoint (s := s) (m := a) (site := site0) i0 image pc (by decide)
    live live (moveRegister_eval s .r14 .rbp 3 live) (by intro bad; cases bad)
  have p1 := prefix_endpoint (s := a) (m := b) (site := site1) i1 image aPC (by decide)
    live live (moveRegister_eval a .rax .rbx 3 live) (by intro bad; cases bad)
  have p2 := prefix_endpoint (s := b) (m := c) (site := site2) i2 image bPC (by decide)
    live cRun rfl (by intro bad; cases bad)
  have p3 := prefix_endpoint (s := c) (m := d) (site := site3) i3 safe cAt (by decide)
    cRun cRun (nextProbe_eval c cRun) (by intro bad; cases bad)
  have p4 := prefix_endpoint (s := d) (m := e) (site := site4) i4 safe dPC (by decide)
    cRun cRun (increaseSkip_eval d cRun) (by intro bad; cases bad)
  have p5 := prefix_endpoint (s := e) (m := f) (site := site5) i5 safe ePC (by decide)
    cRun cRun (compareReg_eval e .rbp .r12 3 cRun) (by intro bad; cases bad)
  have p6 := prefix_endpoint (s := f) (m := t) (site := site6) i6 safe fPC (by decide)
    cRun cRun branched (by intro bad; cases bad)
  refine ⟨t, _, p0.append (p1.append (p2.append (p3.append (p4.append (p5.append p6))))), cRun, cMem,
    ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · change c.regs.r14 = _; rw [cRegs]; rfl
  · change c.regs.r14 + c.regs.rax = _; rw [cRegs]; rfl
  · change c.regs.rbx + c.regs.rax = _; rw [cRegs]; rfl
  · change c.regs.r15 = _; rw [cRegs]; rfl
  · change c.regs.r12 = _; rw [cRegs]; rfl
  · change ((c.regs.set .rbp (c.regs.r14 + c.regs.rax)).set .rbx (c.regs.rbx + c.regs.rax)) = _
    rw [cRegs]
    rfl

  · exact (DataTrace.observation (DataTrace.empty _ _)).append
      ((DataTrace.observation (DataTrace.empty _ _)).append
      ((DataTrace.observation (DataTrace.empty _ _)).append
      ((DataTrace.observation (DataTrace.empty _ _)).append
      ((DataTrace.observation (DataTrace.empty _ _)).append
      ((DataTrace.observation (DataTrace.empty _ _)).append
      (DataTrace.observation (DataTrace.empty _ _)))))))

end Snappy.CompressBlock.X86_64
