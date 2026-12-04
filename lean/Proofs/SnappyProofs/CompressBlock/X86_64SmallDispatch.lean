import SnappyProofs.CompressBlock.X86_64DataTrace
import SnappyProofs.CompressBlock.X86_64SearchInit
import SnappyProofs.CompressBlock.X86_64RegisterOps

namespace Snappy.CompressBlock.X86_64

open X86

private def testLength : Instr := ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩

set_option linter.unusedSimpArgs false in
private theorem testLength_eval (s : Cpu) (live : s.ms = none) :
    let t := step testLength s
    t.flags.zf = decide (s.regs.r9 = 0) ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.rip = s.rip + 3#64 := by
  simp [testLength, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.setFlags, Cpu.undefBit, Cpu.setRip, Regs.get, Flags.logic, Flags.fromResult, Value.isZero,
    Value.trunc_q, beq_iff_eq]
  exact Bool.eq_iff_iff.mpr (by simp)

set_option linter.unusedSimpArgs false in
private theorem takenShort_eval (s : Cpu) (live : s.ms = none) (carry : s.flags.cf = true)
    (target : canonical (s.rip + 6#64 + 670#64) = true) :
    step ⟨.jcc .b 670, 6⟩ s = tableAt s (s.rip + 6#64 + 670#64) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cc.eval, carry, Cpu.setRipChecked, Cpu.setRip, target, tableAt]

set_option linter.unusedSimpArgs false in
private theorem skipEmpty_eval (s : Cpu) (live : s.ms = none) (notEmpty : s.flags.zf = false) :
    step ⟨.jcc .e 127, 2⟩ s = tableAt s (s.rip + 2#64) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cc.eval, notEmpty, Cpu.setRip, tableAt]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
/-- A nonempty input shorter than seventeen bytes enters the linked
single literal path without accessing the scratch table. -/
theorem short_input_dispatch {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 28#64) (live : s.ms = none)
    (nonempty : s.regs.r9 ≠ 0) (short : s.regs.r9.toNat < 17)
    (target : canonical (base + 708#64) = true) :
    ∃ t trace, Prefix base s t 6 trace ∧ t.rip = base + 719#64 ∧ t.ms = none ∧
      t.mem = s.mem ∧ t.regs = (s.regs.set .r13 0).set .r14 s.regs.r9 ∧
      DataTrace (fun _ => False) (fun _ => False) trace := by
  let compare : Site := ⟨28, [0x49, 0x83, 0xf9, 0x11], ⟨.bin .cmp .q (.reg .r9) (.imm 17), 4⟩⟩
  let regular : Site := ⟨32, [0x0f, 0x82, 0x9e, 0x02, 0x00, 0x00], ⟨.jcc .b 670, 6⟩⟩
  let test : Site := ⟨708, [0x4d, 0x85, 0xc9], testLength⟩
  let check : Site := ⟨711, [0x74, 0x7f], ⟨.jcc .e 127, 2⟩⟩
  let clear : Site := ⟨713, [0x45, 0x31, 0xed], clearPendingInstr⟩
  let stop : Site := ⟨716, [0x4d, 0x89, 0xce], ⟨.mov .q (.reg .r14) (.reg .r9), 3⟩⟩
  let a := sizeCompareImm s .r9 17 4
  let b := tableAt a (base + 708#64)
  let c := step testLength b
  let d := tableAt c (base + 713#64)
  let e := step clearPendingInstr d
  let t := moveRegister e .r14 .r9 3
  have i0 : siteAt compare.offset = some compare := by decide +kernel
  have i1 : siteAt regular.offset = some regular := by decide +kernel
  have i2 : siteAt test.offset = some test := by decide +kernel
  have i3 : siteAt check.offset = some check := by decide +kernel
  have i4 : siteAt clear.offset = some clear := by decide +kernel
  have i5 : siteAt stop.offset = some stop := by decide +kernel
  have aPC : a.rip = base + 32#64 := by change s.rip + 4#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have aTarget : a.rip + 6#64 + 670#64 = base + 708#64 := by rw [aPC, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have aCanon : canonical (a.rip + 6#64 + 670#64) = true := by rwa [aTarget]
  have unsigned : a.flags.cf = true := by
    change (sizeCompareImm s .r9 17 4).flags.cf = true
    rw [compareBorrow]
    change decide (s.regs.r9.toNat < 17) = true
    simp [short]
  have intoSmall : step regular.instruction a = b := by
    change step ⟨.jcc .b 670, 6⟩ a = _
    rw [takenShort_eval a live unsigned aCanon, aTarget]
  obtain ⟨zero, cRegs, cMem, cLive, cRip⟩ := testLength_eval b live
  have cPC : c.rip = base + 711#64 := by
    rw [cRip]
    change base + 708#64 + 3#64 = _
    rw [BitVec.add_assoc]
    rfl
  have notEmpty : c.flags.zf = false := by
    change (step testLength b).flags.zf = false
    rw [zero]
    change decide (s.regs.r9 = 0) = false
    exact decide_eq_false_iff_not.mpr nonempty
  have next : step check.instruction c = d := by
    change step ⟨.jcc .e 127, 2⟩ c = _
    rw [skipEmpty_eval c cLive notEmpty, cPC, BitVec.add_assoc]
    rfl
  have cImage : ImageLoaded base c.mem := by rw [cMem]; exact image
  obtain ⟨eRegs, eMem, eLive, eRip⟩ := clearPending_effect d cLive
  have ePC : e.rip = base + 716#64 := by
    rw [eRip]
    change base + 713#64 + 3#64 = _
    rw [BitVec.add_assoc]
    rfl
  have eImage : ImageLoaded base e.mem := by rw [eMem]; exact cImage
  have tPC : t.rip = base + 719#64 := by change e.rip + 3#64 = _; rw [ePC, BitVec.add_assoc]; rfl
  have p0 := prefix_endpoint (s := s) (m := a) (site := compare) i0 image pc
    (by decide) live live (compareImm_eval s .r9 17 4 live) (by intro bad; cases bad)
  have p1 := prefix_endpoint (s := a) (m := b) (site := regular) i1 image aPC
    (by decide) live live intoSmall (by intro bad; cases bad)
  have p2 := prefix_endpoint (s := b) (m := c) (site := test) i2 image rfl
    (by decide) live cLive rfl (by intro bad; cases bad)
  have p3 := prefix_endpoint (s := c) (m := d) (site := check) i3 cImage cPC
    (by decide) cLive cLive next (by intro bad; cases bad)
  have p4 := prefix_endpoint (s := d) (m := e) (site := clear) i4 cImage rfl
    (by decide) cLive eLive rfl (by intro bad; cases bad)
  have p5 := prefix_endpoint (s := e) (m := t) (site := stop) i5 eImage ePC
    (by decide) eLive eLive (moveRegister_eval e .r14 .r9 3 eLive) (by intro bad; cases bad)
  refine ⟨t, _, p0.append (p1.append (p2.append (p3.append (p4.append p5)))), tPC, eLive, eMem.trans cMem, ?_, ?_⟩
  · change e.regs.set .r14 e.regs.r9 = _
    rw [eRegs]
    change (c.regs.set .r13 0).set .r14 c.regs.r9 = _
    rw [cRegs]
    rfl
  · exact (DataTrace.observation (DataTrace.empty _ _)).append
      ((DataTrace.observation (DataTrace.empty _ _)).append
      ((DataTrace.observation (DataTrace.empty _ _)).append
      ((DataTrace.observation (DataTrace.empty _ _)).append
      ((DataTrace.observation (DataTrace.empty _ _)).append
      (DataTrace.observation (DataTrace.empty _ _))))))

end Snappy.CompressBlock.X86_64
