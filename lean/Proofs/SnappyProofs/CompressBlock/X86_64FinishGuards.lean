import SnappyProofs.CompressBlock.X86_64RegisterOps

namespace Snappy.CompressBlock.X86_64

open X86

private theorem move_and_compare {s : Cpu} {base : Val}
    (dest source testReg limitReg : GPR) (jump : Val) (move cmp branch : Site) (branchLength : Nat)
    (moveLinked : siteAt move.offset = some move) (cmpLinked : siteAt cmp.offset = some cmp)
    (branchLinked : siteAt branch.offset = some branch)
    (moveDec : move.instruction = ⟨.mov .q (.reg dest) (.reg source), 3⟩)
    (cmpDec : cmp.instruction = ⟨.bin .cmp .q (.reg testReg) (.reg limitReg), 3⟩)
    (branchDec : branch.instruction = ⟨.jcc .ae jump, branchLength⟩)
    (cmpOffset : cmp.offset = move.offset + 3) (branchOffset : branch.offset = cmp.offset + 3)
    (fit : branch.offset < 2 ^ 64)
    (image : ImageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 move.offset) (live : s.ms = none)
    (target : canonical (base + BitVec.ofNat 64 (branch.offset + branchLength) + jump) = true) :
    let regs := s.regs.set dest (s.regs.get source)
    ∃ t trace, Prefix base s t 3 trace ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = regs ∧
      t.rip = base + BitVec.ofNat 64 (branch.offset + branchLength) +
        (if (regs.get testReg).toNat < (regs.get limitReg).toNat then 0 else jump) ∧
      DataTrace (fun _ => False) (fun _ => False) trace := by
  let a := moveRegister s dest source 3
  let b := sizeCompareImm a testReg (a.regs.get limitReg) 3
  let t := tableAt b (base + BitVec.ofNat 64 (branch.offset + branchLength) +
    (if (a.regs.get testReg).toNat < (a.regs.get limitReg).toNat then 0 else jump))
  have aPC : a.rip = base + BitVec.ofNat 64 cmp.offset := by
    change s.rip + BitVec.ofNat 64 3 = _
    rw [pc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, cmpOffset]
  have bPC : b.rip = base + BitVec.ofNat 64 branch.offset := by
    change a.rip + BitVec.ofNat 64 3 = _
    rw [aPC, BitVec.add_assoc, BitVec.ofNat_add_ofNat, branchOffset]
  have next : b.rip + BitVec.ofNat 64 branchLength = base + BitVec.ofNat 64 (branch.offset + branchLength) := by
    rw [bPC, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have canon : canonical (b.rip + BitVec.ofNat 64 branchLength + jump) = true := by
    rw [next]
    exact target
  have taken : step branch.instruction b = t := by
    rw [branchDec, aboveEqual_eval b jump branchLength live canon]
    have flag : b.flags.cf = decide ((a.regs.get testReg).toNat < (a.regs.get limitReg).toNat) :=
      compareBorrow a testReg (a.regs.get limitReg) 3
    rw [flag, next]
    by_cases before : (a.regs.get testReg).toNat < (a.regs.get limitReg).toNat <;> simp [t, before]
  have p0 := prefix_endpoint (s := s) (m := a) (site := move) moveLinked image pc
    (by rw [branchOffset, cmpOffset] at fit; omega) live live
    (by rw [moveDec]; exact moveRegister_eval s dest source 3 live)
    (by rw [moveDec]; intro bad; cases bad)
  have p1 := prefix_endpoint (s := a) (m := b) (site := cmp) cmpLinked image aPC
    (by rw [branchOffset] at fit; omega) live live
    (by rw [cmpDec]; exact compareReg_eval a testReg limitReg 3 live)
    (by rw [cmpDec]; intro bad; cases bad)
  have p2 := prefix_endpoint (s := b) (m := t) (site := branch) branchLinked image bPC
    fit live live taken (by rw [branchDec]; intro bad; cases bad)
  refine ⟨t, _, p0.append (p1.append p2), live, rfl, rfl, rfl, ?_⟩
  apply DataTrace.append
  · apply DataTrace.observation
    unfold Site.dataAccesses
    rw [moveDec]
    exact DataTrace.empty _ _
  apply DataTrace.append
  · apply DataTrace.observation
    unfold Site.dataAccesses
    rw [cmpDec]
    exact DataTrace.empty _ _
  · apply DataTrace.observation
    unfold Site.dataAccesses
    rw [branchDec]
    exact DataTrace.empty _ _

/-- After a copy the next pending literal begins at the completed
match. The end margin determines whether the table may be refreshed. -/
theorem after_copy_guard {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 480#64) (live : s.ms = none)
    (canonicalTail : canonical (base + 570#64) = true) :
    ∃ t trace, Prefix base s t 3 trace ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs.set .r13 s.regs.r14 ∧
      t.rip = (base + if s.regs.r14.toNat < s.regs.r12.toNat then 488#64 else 570#64) ∧ DataTrace (fun _ => False) (fun _ => False) trace := by
  let move : Site := ⟨480, [0x4d, 0x89, 0xf5], ⟨.mov .q (.reg .r13) (.reg .r14), 3⟩⟩
  let cmp : Site := ⟨483, [0x4d, 0x39, 0xe6], ⟨.bin .cmp .q (.reg .r14) (.reg .r12), 3⟩⟩
  let branch : Site := ⟨486, [0x73, 0x52], ⟨.jcc .ae 82, 2⟩⟩
  have canon : canonical (base + 488#64 + 82#64) = true := by rw [BitVec.add_assoc]; exact canonicalTail
  obtain ⟨t, trace, ran, tLive, tMem, tRegs, tPC, traceData⟩ :=
    move_and_compare .r13 .r14 .r14 .r12 82 move cmp branch 2 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) rfl rfl rfl rfl rfl (by decide) image pc live canon
  refine ⟨t, trace, ran, tLive, tMem, tRegs, ?_, traceData⟩
  rw [tPC]
  change base + 488#64 + (if s.regs.r14.toNat < s.regs.r12.toNat then 0#64 else 82#64) = _
  by_cases continued : s.regs.r14.toNat < s.regs.r12.toNat <;> simp [continued, BitVec.add_assoc]

/-- The final literal spans the pending position through the input
length, or is omitted when no bytes are pending. -/
theorem final_literal_guard {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 570#64) (live : s.ms = none)
    (canonicalOutput : canonical (base + 840#64) = true) :
    ∃ t trace, Prefix base s t 3 trace ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs.set .r14 s.regs.r9 ∧
      t.rip = (base + if s.regs.r13.toNat < s.regs.r9.toNat then 582#64 else 840#64) ∧ DataTrace (fun _ => False) (fun _ => False) trace := by
  let move : Site := ⟨570, [0x4d, 0x89, 0xce], ⟨.mov .q (.reg .r14) (.reg .r9), 3⟩⟩
  let cmp : Site := ⟨573, [0x4d, 0x39, 0xcd], ⟨.bin .cmp .q (.reg .r13) (.reg .r9), 3⟩⟩
  let branch : Site := ⟨576, [0x0f, 0x83, 2, 1, 0, 0], ⟨.jcc .ae 258, 6⟩⟩
  have canon : canonical (base + 582#64 + 258#64) = true := by rw [BitVec.add_assoc]; exact canonicalOutput
  obtain ⟨t, trace, ran, tLive, tMem, tRegs, tPC, traceData⟩ :=
    move_and_compare .r14 .r9 .r13 .r9 258 move cmp branch 6 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) rfl rfl rfl rfl rfl (by decide) image pc live canon
  refine ⟨t, trace, ran, tLive, tMem, tRegs, ?_, traceData⟩
  rw [tPC]
  change base + 582#64 + (if s.regs.r13.toNat < s.regs.r9.toNat then 0#64 else 258#64) = _
  by_cases pending : s.regs.r13.toNat < s.regs.r9.toNat <;> simp [pending, BitVec.add_assoc]

end Snappy.CompressBlock.X86_64
