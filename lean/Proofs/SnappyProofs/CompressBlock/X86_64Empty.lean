import SnappyProofs.CompressBlock.X86_64Publish

namespace Snappy.CompressBlock.X86_64

open X86

private def emptyTest : Instr := ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩

set_option linter.unusedSimpArgs false in
private theorem below_taken (s : Cpu) (displacement : Val) (len : Nat) (live : s.ms = none)
    (below : s.flags.cf = true) (canonicalTarget : canonical (s.rip + BitVec.ofNat 64 len + displacement) = true) :
    step ⟨.jcc .b displacement, len⟩ s =
      tableAt s (s.rip + BitVec.ofNat 64 len + displacement) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cc.eval, below,
    Cpu.setRipChecked, Cpu.setRip, canonicalTarget, tableAt]

set_option linter.unusedSimpArgs false in
private theorem equal_taken (s : Cpu) (displacement : Val) (len : Nat) (live : s.ms = none)
    (equal : s.flags.zf = true) (canonicalTarget : canonical (s.rip + BitVec.ofNat 64 len + displacement) = true) :
    step ⟨.jcc .e displacement, len⟩ s =
      tableAt s (s.rip + BitVec.ofNat 64 len + displacement) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cc.eval, equal,
    Cpu.setRipChecked, Cpu.setRip, canonicalTarget, tableAt]

set_option linter.unusedSimpArgs false in
private theorem testEmpty_effect (s : Cpu) (live : s.ms = none) (empty : s.regs.r9 = 0) :
    let t := step emptyTest s
    t.flags.zf = true ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧ t.rip = s.rip + 3#64 := by
  simp [emptyTest, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.get, empty,
    Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
/-- The real linked zero-length dispatch reaches publication without
touching the output span or scratch table. -/
theorem skip_empty_input {s : Cpu} {base : Val}
    (image : ImageLoaded base s.mem) (pc : s.rip = base + 28#64) (live : s.ms = none)
    (empty : s.regs.r9 = 0)
    (branchA : canonical (base + 708#64) = true) (branchB : canonical (base + 840#64) = true) :
    ∃ t trace, Prefix base s t 4 trace ∧ t.rip = base + 840#64 ∧ t.ms = none ∧
      t.mem = s.mem ∧ t.regs = s.regs ∧ DataTrace (fun _ => False) (fun _ => False) trace := by
  let cmpSite : Site := ⟨28, [0x49, 0x83, 0xf9, 0x11], ⟨.bin .cmp .q (.reg .r9) (.imm 17), 4⟩⟩
  let belowSite : Site := ⟨32, [0x0f, 0x82, 0x9e, 0x02, 0, 0], ⟨.jcc .b 670, 6⟩⟩
  let testSite : Site := ⟨708, [0x4d, 0x85, 0xc9], emptyTest⟩
  let equalSite : Site := ⟨711, [0x74, 0x7f], ⟨.jcc .e 127, 2⟩⟩
  let a := sizeCompareImm s .r9 17 4
  let b := tableAt a (base + 708#64)
  let c := step emptyTest b
  let final := tableAt c (base + 840#64)
  have i0 : siteAt cmpSite.offset = some cmpSite := by decide +kernel
  have i1 : siteAt belowSite.offset = some belowSite := by decide +kernel
  have i2 : siteAt testSite.offset = some testSite := by decide +kernel
  have i3 : siteAt equalSite.offset = some equalSite := by decide +kernel
  have pcA : a.rip = base + 32#64 := by
    change s.rip + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have below : a.flags.cf = true := by
    change (sizeCompareImm s .r9 17 4).flags.cf = _
    rw [compareBorrow]
    simp [Regs.get, empty]
  have smallTarget : a.rip + 6#64 + 670#64 = base + 708#64 := by
    rw [pcA, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have smallCanon : canonical (a.rip + BitVec.ofNat 64 6 + (670 : Val)) = true := by
    change canonical (a.rip + 6#64 + 670#64) = true
    rw [smallTarget]
    exact branchA
  have f1 : step belowSite.instruction a = b := by
    change step ⟨.jcc .b 670, 6⟩ a = _
    rw [below_taken a 670 6 live below smallCanon]
    change tableAt a (a.rip + 6#64 + 670#64) = _
    rw [smallTarget]
  obtain ⟨zero, regs, mem, cLive, cRip⟩ := testEmpty_effect b live empty
  have pcC : c.rip = base + 711#64 := by
    rw [cRip]
    change (base + 708#64) + 3#64 = _
    rw [BitVec.add_assoc]
    rfl
  have endTarget : c.rip + 2#64 + 127#64 = base + 840#64 := by
    rw [pcC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have endCanon : canonical (c.rip + BitVec.ofNat 64 2 + (127 : Val)) = true := by
    change canonical (c.rip + 2#64 + 127#64) = true
    rw [endTarget]
    exact branchB
  have f3 : step equalSite.instruction c = final := by
    change step ⟨.jcc .e 127, 2⟩ c = _
    rw [equal_taken c 127 2 cLive zero endCanon]
    change tableAt c (c.rip + 2#64 + 127#64) = _
    rw [endTarget]
  have lastImage : ImageLoaded base c.mem := by rwa [mem]
  have p0 := prefix_endpoint (s := s) (m := a) (site := cmpSite) i0 image pc
    (by decide) live live (compareImm_eval s .r9 17 4 live) (by intro bad; cases bad)
  have p1 := prefix_endpoint (s := a) (m := b) (site := belowSite) i1 image pcA
    (by decide) live live f1 (by intro bad; cases bad)
  have p2 := prefix_endpoint (s := b) (m := c) (site := testSite) i2 image rfl
    (by decide) live cLive rfl (by intro bad; cases bad)
  have p3 := prefix_endpoint (s := c) (m := final) (site := equalSite) i3 lastImage pcC
    (by decide) cLive cLive f3 (by intro bad; cases bad)
  refine ⟨final, _, p0.append (p1.append (p2.append p3)), rfl, cLive, mem, regs, ?_⟩
  exact (DataTrace.observation (DataTrace.empty _ _)).append
      ((DataTrace.observation (DataTrace.empty _ _)).append
      ((DataTrace.observation (DataTrace.empty _ _)).append
      (DataTrace.observation (DataTrace.empty _ _))))

/-- The complete return-delimited suffix for an admitted empty source
after the descriptor loads. The output cursor remains at its initial address. -/
theorem empty_input_suffix {s : Cpu} {base : Val}
    (image : ImageLoaded base s.mem) (pc : s.rip = base + 28#64) (live : s.ms = none)
    (empty : s.regs.r9 = 0)
    (branchA : canonical (base + 708#64) = true) (branchB : canonical (base + 840#64) = true)
    (cursorCode : ∀ offset < 864, ¬ ContainsByte (cursorSlot s) 8 (base + BitVec.ofNat 64 offset))
    (target : canonical ((s.mem.writeSize .q (cursorSlot s) s.regs.r10).readSize .q (s.regs.rsp + 56#64)) = true) :
    ∃ t trace, Invocation base s t 15 trace ∧ t.ms = none ∧ t.regs.rax = 0 ∧
      t.regs.rsp = s.regs.rsp + 64#64 ∧ t.mem = s.mem.writeSize .q (cursorSlot s) s.regs.r10 ∧
      t.rip = t.mem.readSize .q (s.regs.rsp + 56#64) := by
  obtain ⟨ready, _, jumped, atPublication, readyLive, before, sameRegs, _emptyObserved⟩ :=
    skip_empty_input image pc live empty branchA branchB
  have readyImage : ImageLoaded base ready.mem := by rwa [before]
  have sameCursor : cursorSlot ready = cursorSlot s := by
    unfold cursorSlot
    rw [before, sameRegs]
  have address : canonical ((ready.mem.writeSize .q (cursorSlot ready) ready.regs.r10).readSize .q (ready.regs.rsp + 56#64)) = true := by
    rw [before, sameRegs, sameCursor]
    exact target
  have noCode : ∀ offset < 864, ¬ContainsByte (cursorSlot ready) 8 (base + BitVec.ofNat 64 offset) := by rwa [sameCursor]
  obtain ⟨final, _, returned, finalLive, status, stack, mem, link, _⟩ :=
    publish_and_return readyImage atPublication readyLive noCode address
  rw [sameRegs] at stack link
  rw [sameRegs, sameCursor, before] at mem
  exact ⟨final, _, jumped.finish returned, finalLive, status, stack, mem, link⟩

end Snappy.CompressBlock.X86_64
