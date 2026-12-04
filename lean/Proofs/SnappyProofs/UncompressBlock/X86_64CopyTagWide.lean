import SnappyProofs.UncompressBlock.X86_64CopyDispatch
import SnappyProofs.UncompressBlock.X86_64CopyField
import SnappyProofs.UncompressBlock.X86_64Segment

namespace Snappy.UncompressBlock.X86_64

open X86

private def widePrefix : List (Nat × Instr) :=
  [(235, ⟨.mov .d (.reg .rdi) (.reg .rax), 2⟩),
   (237, ⟨.shift .shr .d (.reg .rdi) (.imm8 2), 3⟩),
   (240, ⟨.un .inc .d (.reg .rdi), 2⟩),
   (242, ⟨.mov .q (.reg .rsi) (.reg .r8), 3⟩),
   (245, ⟨.bin .sub .q (.reg .rsi) (.reg .rdx), 3⟩),
   (248, ⟨.bin .cmp .d (.reg .rcx) (.imm 2), 3⟩)]

private def widthBranch : Instr := ⟨.jcc .ne 15, 2⟩

private theorem widthBranch_at : AtEncoding 251 widthBranch := by decide +kernel

private theorem widePrefix_image :
    widePrefix.all (fun (offset, instruction) => decide (AtEncoding offset instruction)) = true := by decide +kernel

private def wideStates : List Nat := [235, 237, 240, 242, 245, 248, 251]

private def evalWide (current : Cpu) (count : Nat) : Cpu := replaySegment (widePrefix.take count) current

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
private theorem wide_view (initial current : Cpu) (count : Nat) (inside : count ≤ 6)
    (running : current.ms = none) (pc : current.rip = initial.rip + 235#64) :
    let next := evalWide current count
    next.rip = initial.rip + BitVec.ofNat 64 wideStates[count]! ∧ next.mem = current.mem ∧ next.ms = none := by
  have cases : count = 0 ∨ count = 1 ∨ count = 2 ∨ count = 3 ∨ count = 4 ∨ count = 5 ∨ count = 6 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [evalWide, replaySegment, widePrefix, wideStates, step, Cpu.stopped, running,
      Op.lockIllegal, Operand.isMem, wellFormed2, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
      Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.get, Regs.set, Flags.shiftCount,
      BitVec.add_assoc, pc]

private theorem wide_pc_index (index : Nat) (inside : index < 6) :
    (widePrefix[index]!).1 = wideStates[index]! := by
  have all : ∀ i : Fin 6, (widePrefix[i.val]!).1 = wideStates[i.val]! := by decide
  exact all ⟨index, inside⟩

private theorem replay_wide_prefix {initial : CallState} {current : Cpu} (count : Nat) (inside : count ≤ 6)
    (loaded : ImageLoaded initial.cpu.rip current.mem) (running : current.ms = none)
    (pc : current.rip = initial.cpu.rip + 235#64) :
    ∃ trace, trace.length = count ∧ Traced initial.cpu.rip trace current (evalWide current count) ∧ ReadFree trace := by
  induction count with
  | zero => exact ⟨[], rfl, .done _, ReadFree.nil⟩
  | succ count ih =>
    obtain ⟨trace, length, path, priorFree⟩ := ih (by omega)
    have bounded : count < widePrefix.length := by
      have size : widePrefix.length = 6 := rfl
      omega
    let site := widePrefix[count]!
    let before := evalWide current count
    have view := wide_view initial.cpu current count (by omega) running pc
    have next := wide_view initial.cpu current (count + 1) inside running pc
    have membership : site ∈ widePrefix := by
      unfold site
      rw [getElem!_pos widePrefix count bounded]
      exact List.getElem_mem _
    have encoding : AtEncoding site.1 site.2 :=
      of_decide_eq_true (List.all_eq_true.mp widePrefix_image site membership)
    have atSite : before.rip = initial.cpu.rip + BitVec.ofNat 64 site.1 := by
      have offset : site.1 = wideStates[count]! := wide_pc_index count (by omega)
      rw [offset]
      exact view.1
    have successor : evalWide current (count + 1) = step site.2 before := by
      unfold evalWide replaySegment
      rw [List.take_succ_eq_append_getElem bounded, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      unfold site
      rw [getElem!_pos widePrefix count bounded]
      rfl
    have stepLive : (step site.2 before).ms = none := successor ▸ next.2.2
    have readOnly : dataSite site.1 = .none := by
      have every : widePrefix.all (fun site => dataSite site.1 == .none) = true := by decide +kernel
      exact beq_iff_eq.mp (List.all_eq_true.mp every site membership)
    obtain ⟨last, size, ran, stepFree⟩ := replay_readfree encoding (view.2.1.symm ▸ loaded) atSite view.2.2 stepLive
      (by rw [readOnly]; exact True.intro)
    rw [← successor] at ran
    exact ⟨trace ++ last, by simp [length, size], path.append ran, priorFree.append stepFree⟩

private def wideCopyLengthBits (tag : BitVec 8) : Val :=
  Value.trunc .d (Value.trunc .d (Value.trunc .d (Value.trunc .d (tag.zeroExtend 64) >>> 2)) + 1)

private theorem fixedWideArithmetic :
    ∀ t : Fin 256,
      wideCopyLengthBits (BitVec.ofNat 8 t.val) = BitVec.ofNat 64 (t.val / 4 + 1) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
set_option linter.unusedSimpArgs false in
private theorem wide_words (current : Cpu) (tag : BitVec 8) (kind : Nat) (running : current.ms = none)
    (value : current.regs.rax = tag.zeroExtend 64) (kindWord : current.regs.rcx = BitVec.ofNat 64 kind)
    (wide : kind = 2 ∨ kind = 3) :
    let final := evalWide current 6
    final.flags.zf = decide (kind = 2) ∧
      final.regs.rdi = wideCopyLengthBits tag ∧ final.regs.rsi = current.regs.r8 - current.regs.rdx ∧
      final.regs.rdx = current.regs.rdx ∧ final.regs.r8 = current.regs.r8 ∧
      final.regs.r9 = current.regs.r9 ∧ final.regs.r10 = current.regs.r10 ∧ final.regs.r11 = current.regs.r11 ∧
      final.regs.rsp = current.regs.rsp := by
  rcases wide with rfl | rfl <;>
    simp [evalWide, replaySegment, widePrefix, step, Cpu.stopped, running, Op.lockIllegal, Operand.isMem,
      wellFormed2, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Cpu.undefBit, Regs.get, Regs.set, Flags.shiftCount, Flags.addResult, Flags.sub, Flags.subResult,
      Flags.fromResult, Value.isZero, Value.writeView, value, kindWord, wideCopyLengthBits,
      show Value.trunc .d 1#64 = 1#64 from rfl, show Value.trunc .d 2#64 = 2#64 from rfl,
      show Value.trunc .d 3#64 = 3#64 from rfl, show Value.trunc .d 0#64 = 0#64 from rfl, show Value.trunc .d (1#64) ≠ 0#64 by decide, Value.trunc_q]

theorem replay_copy_wide_dispatch {initial : CallState} {current : Cpu} {tag : BitVec 8}
    (entry : CallEntry initial) (image : ImageLoaded initial.cpu.rip current.mem)
    (running : current.ms = none) (pc : current.rip = initial.cpu.rip + 235#64)
    (value : current.regs.rax = tag.zeroExtend 64) (kind : current.regs.rcx = BitVec.ofNat 64 (tag.toNat % 4))
    (wide : tag.toNat % 4 = 2 ∨ tag.toNat % 4 = 3) :
    ∃ final trace, trace.length = 7 ∧ Traced initial.cpu.rip trace current final ∧ ReadFree trace ∧
      final.rip = initial.cpu.rip + (if tag.toNat % 4 = 2 then 253#64 else 268#64) ∧
      final.regs.rdi = BitVec.ofNat 64 (tag.toNat / 4 + 1) ∧ final.regs.rsi = current.regs.r8 - current.regs.rdx ∧
      final.regs.rdx = current.regs.rdx ∧ final.regs.r8 = current.regs.r8 ∧
      final.regs.r9 = current.regs.r9 ∧ final.regs.r10 = current.regs.r10 ∧ final.regs.r11 = current.regs.r11 ∧
      final.regs.rsp = current.regs.rsp ∧ final.mem = current.mem ∧ final.ms = none := by
  let prefixState := evalWide current 6
  have view := wide_view initial.cpu current 6 (by decide) running pc
  obtain ⟨first, firstLen, replay, prefixFree⟩ := replay_wide_prefix 6 (by decide) image running pc
  have prefixPC : prefixState.rip = initial.cpu.rip + 251#64 := view.1
  have words := wide_words current tag (tag.toNat % 4) running value kind wide
  change prefixState.flags.zf = _ ∧ prefixState.regs.rdi = _ ∧ prefixState.regs.rsi = _ ∧ prefixState.regs.rdx = _ ∧
    prefixState.regs.r8 = _ ∧ prefixState.regs.r9 = _ ∧ prefixState.regs.r10 = _ ∧ prefixState.regs.r11 = _ ∧
    prefixState.regs.rsp = _ at words
  have exactLength := fixedWideArithmetic ⟨tag.toNat, tag.isLt⟩
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at exactLength
  have target : canonical (prefixState.rip + 2#64 + 15#64) = true := by
    rw [prefixPC, BitVec.add_assoc, BitVec.add_assoc]
    exact code_address entry (show 268 < 385 by decide)
  let final := step widthBranch prefixState
  have effect := branch prefixState .ne 15 2 view.2.2 target
  change final = _ at effect
  have finalLive : final.ms = none := by rw [effect]; exact view.2.2
  have finalPC : final.rip = initial.cpu.rip + (if tag.toNat % 4 = 2 then 253#64 else 268#64) := by
    rw [effect]
    by_cases narrow : tag.toNat % 4 = 2 <;>
      simp [Cc.eval, words.1, prefixPC, narrow, BitVec.add_assoc]
  obtain ⟨second, secondLen, branched, branchFree⟩ := replay_readfree widthBranch_at (view.2.1.symm ▸ image)
    prefixPC view.2.2 finalLive
  refine ⟨final, first ++ second, by simp [firstLen, secondLen], replay.append branched, prefixFree.append branchFree, finalPC,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, finalLive⟩
  · rw [effect]; exact words.2.1.trans exactLength
  · rw [effect]; exact words.2.2.1
  · rw [effect]; exact words.2.2.2.1
  · rw [effect]; exact words.2.2.2.2.1
  · rw [effect]; exact words.2.2.2.2.2.1
  · rw [effect]; exact words.2.2.2.2.2.2.1
  · rw [effect]; exact words.2.2.2.2.2.2.2.1
  · rw [effect]; exact words.2.2.2.2.2.2.2.2
  · rw [effect]; exact view.2.1


end Snappy.UncompressBlock.X86_64
