import SnappyProofs.UncompressBlock.X86_64Bounds
import SnappyProofs.UncompressBlock.X86_64Segment

namespace Snappy.UncompressBlock.X86_64

open X86

private def offsetTest : Instr := ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩
private def rejectZero : Instr := ⟨.jcc .e 94, 2⟩

private theorem offsetSites : AtEncoding 280 offsetTest ∧ AtEncoding 283 rejectZero := by
  decide +kernel

set_option linter.unusedSimpArgs false in
private theorem test_offset (state : Cpu) (running : state.ms = none) :
    let next := step offsetTest state
    next.flags.zf = decide (state.regs.rsi = 0#64) ∧ next.rip = state.rip + 3 ∧
      next.regs = state.regs ∧ next.mem = state.mem ∧ next.ms = none := by
  simp [offsetTest, step, Cpu.stopped, running, Op.lockIllegal, Operand.isMem, wellFormed2, Cpu.readOperand,
    Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.get, Flags.logic, Flags.fromResult,
    Value.isZero, Value.trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp

theorem replay_offset_check {initial : CallState} {current : Cpu}
    (entry : CallEntry initial) (loaded : ImageLoaded initial.cpu.rip current.mem)
    (running : current.ms = none) (atOffset : current.rip = initial.cpu.rip + 280) :
    ∃ final trace, trace.length = 2 ∧ Traced initial.cpu.rip trace current final ∧ ReadFree trace ∧
      final.rip = initial.cpu.rip + (if current.regs.rsi = 0#64 then 379#64 else 285#64) ∧
      final.regs = current.regs ∧ final.mem = current.mem ∧ final.ms = none := by
  let tested := step offsetTest current
  have test := test_offset current running
  change tested.flags.zf = _ ∧ tested.rip = _ ∧ tested.regs = _ ∧ tested.mem = _ ∧ tested.ms = _ at test
  have pc : tested.rip = initial.cpu.rip + 283 := by
    rw [test.2.1, atOffset, BitVec.add_assoc]
    rfl
  have target : canonical (tested.rip + 2#64 + 94#64) = true := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    exact code_address entry (show 379 < 385 by decide)
  let final := step rejectZero tested
  have effect := branch tested .e 94 2 test.2.2.2.2 target
  change final = _ at effect
  have finalPC : final.rip = initial.cpu.rip + (if current.regs.rsi = 0#64 then 379#64 else 285#64) := by
    rw [effect]
    by_cases zero : current.regs.rsi = 0#64 <;> simp [Cc.eval, test.1, pc, zero, BitVec.add_assoc]
  have live : final.ms = none := by rw [effect]; exact test.2.2.2.2
  obtain ⟨a, an, testTrace, aFree⟩ := replay_readfree offsetSites.1 loaded atOffset running test.2.2.2.2
  obtain ⟨b, bn, branchTrace, bFree⟩ := replay_readfree offsetSites.2 (test.2.2.2.1.symm ▸ loaded) pc test.2.2.2.2 live
  exact ⟨final, a ++ b, by simp [an, bn], testTrace.append branchTrace,
    aFree.append bFree, finalPC, by rw [effect]; exact test.2.2.1, by rw [effect]; exact test.2.2.2.1, live⟩

private def copySetup : List (Nat × Instr) :=
  [(307, ⟨.mov .q (.reg .rcx) (.reg .r11), 3⟩),
   (310, ⟨.bin .sub .q (.reg .rcx) (.reg .rsi), 3⟩),
   (313, ⟨.bin .cmp .q (.reg .rsi) (.imm 8), 4⟩)]

private def chooseCopyLoop : Instr := ⟨.jcc .b 26, 2⟩

private theorem copySetup_image :
    copySetup.all (fun (offset, instruction) => decide (AtEncoding offset instruction)) = true ∧
      AtEncoding 317 chooseCopyLoop := by decide +kernel

private def evalSetup (state : Cpu) (count : Nat) : Cpu := replaySegment (copySetup.take count) state
private def setupPCs : List Nat := [307, 310, 313, 317]

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem setup_view (base : Val) (state : Cpu) (running : state.ms = none)
    (pc : state.rip = base + 307#64) (count : Nat) (inside : count ≤ 3) :
    let next := evalSetup state count
    next.rip = base + BitVec.ofNat 64 setupPCs[count]! ∧ next.mem = state.mem ∧ next.ms = none := by
  have cases : count = 0 ∨ count = 1 ∨ count = 2 ∨ count = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;>
    simp [evalSetup, replaySegment, copySetup, setupPCs, step, Cpu.stopped, running, Op.lockIllegal,
      Operand.isMem, wellFormed2, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
      Cpu.setFlags, Regs.get, Regs.set, Flags.subResult, Value.writeView, Value.trunc_q, pc, BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
private theorem setup_registers (state : Cpu) (running : state.ms = none) :
    let next := evalSetup state 3
    next.regs = state.regs.set .rcx (state.regs.r11 - state.regs.rsi) ∧
      next.flags.cf = decide (state.regs.rsi.toNat < 8) := by
  simp [evalSetup, replaySegment, copySetup, step, Cpu.stopped, running, Op.lockIllegal,
    Operand.isMem, wellFormed2, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Cpu.setFlags, Regs.get, Regs.set, Flags.subResult, Value.writeView, Value.trunc_q, compare_q_borrow]

private theorem replay_setup_prefix {initial : CallState} {current : Cpu} (count : Nat) (inside : count ≤ 3)
    (image : ImageLoaded initial.cpu.rip current.mem) (running : current.ms = none)
    (pc : current.rip = initial.cpu.rip + 307#64) :
    ∃ trace, trace.length = count ∧ Traced initial.cpu.rip trace current (evalSetup current count) ∧ ReadFree trace := by
  induction count with
  | zero => exact ⟨[], rfl, .done _, ReadFree.nil⟩
  | succ count ih =>
    obtain ⟨trace, length, replay, priorFree⟩ := ih (by omega)
    have size : copySetup.length = 3 := rfl
    have bounded : count < copySetup.length := by omega
    let site := copySetup[count]!
    let before := evalSetup current count
    have view := setup_view initial.cpu.rip current running pc count (by omega)
    have next := setup_view initial.cpu.rip current running pc (count + 1) inside
    have membership : site ∈ copySetup := by
      unfold site
      rw [getElem!_pos copySetup count bounded]
      exact List.getElem_mem _
    have encoding : AtEncoding site.1 site.2 :=
      of_decide_eq_true (List.all_eq_true.mp copySetup_image.1 site membership)
    have atSite : before.rip = initial.cpu.rip + BitVec.ofNat 64 site.1 := by
      have all : ∀ i : Fin 3, (copySetup[i.val]!).1 = setupPCs[i.val]! := by decide
      have offset : site.1 = setupPCs[count]! := all ⟨count, by omega⟩
      rw [offset]
      exact view.1
    have successor : evalSetup current (count + 1) = step site.2 before := by
      unfold evalSetup replaySegment
      rw [List.take_succ_eq_append_getElem bounded, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      unfold site
      rw [getElem!_pos copySetup count bounded]
      rfl
    have live : (step site.2 before).ms = none := successor ▸ next.2.2
    have readOnly : dataSite site.1 = .none := by
      have every : copySetup.all (fun site => dataSite site.1 == .none) = true := by decide +kernel
      exact beq_iff_eq.mp (List.all_eq_true.mp every site membership)
    obtain ⟨last, n, ran, stepFree⟩ := replay_readfree encoding (view.2.1.symm ▸ image) atSite view.2.2 live
      (by rw [readOnly]; exact True.intro)
    rw [← successor] at ran
    exact ⟨trace ++ last, by simp [length, n], replay.append ran, priorFree.append stepFree⟩

theorem replay_copy_setup {initial : CallState} {current : Cpu}
    (entry : CallEntry initial) (image : ImageLoaded initial.cpu.rip current.mem)
    (running : current.ms = none) (pc : current.rip = initial.cpu.rip + 307#64) :
    ∃ final trace, trace.length = 4 ∧ Traced initial.cpu.rip trace current final ∧ ReadFree trace ∧
      final.rip = initial.cpu.rip + (if current.regs.rsi.toNat < 8 then 345#64 else 319#64) ∧
      final.regs = current.regs.set .rcx (current.regs.r11 - current.regs.rsi) ∧
      final.mem = current.mem ∧ final.ms = none := by
  let prepared := evalSetup current 3
  have view := setup_view initial.cpu.rip current running pc 3 (by decide)
  have regs := setup_registers current running
  change prepared.regs = _ ∧ prepared.flags.cf = _ at regs
  have prefixPC : prepared.rip = initial.cpu.rip + 317#64 := view.1
  have target : canonical (prepared.rip + 2#64 + 26#64) = true := by
    rw [prefixPC, BitVec.add_assoc, BitVec.add_assoc]
    exact code_address entry (show 345 < 385 by decide)
  let final := step chooseCopyLoop prepared
  have effect := branch prepared .b 26 2 view.2.2 target
  change final = _ at effect
  have live : final.ms = none := by rw [effect]; exact view.2.2
  have finalPC : final.rip = initial.cpu.rip + (if current.regs.rsi.toNat < 8 then 345#64 else 319#64) := by
    rw [effect]
    by_cases small : current.regs.rsi.toNat < 8 <;> simp [Cc.eval, regs.2, prefixPC, small, BitVec.add_assoc]
  obtain ⟨first, firstLen, ran, prefixFree⟩ := replay_setup_prefix 3 (by decide) image running pc
  obtain ⟨second, secondLen, chosen, branchFree⟩ := replay_readfree copySetup_image.2 (view.2.1.symm ▸ image) prefixPC view.2.2 live
  exact ⟨final, first ++ second, by simp [firstLen, secondLen], ran.append chosen, prefixFree.append branchFree, finalPC,
    by rw [effect]; exact regs.1, by rw [effect]; exact view.2.1, live⟩


end Snappy.UncompressBlock.X86_64
