import SnappyProofs.Uncompress.X86_64PrefixTrace

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (CallState Region Site callEntry containsOffset distinctAddresses)
open Snappy.GetUncompressedLength.X86_64
  (prefixState prefixInstructions sameMachineFrame readOtherWord readSize_writeSize_q validSubregion disjointSubregions)

def readerStart (start : Invocation) : CallState := readerState start (readerPreparation start.cpu)

private theorem readerTarget {start : Invocation} (entry : Entry start) :
    canonical (readerBase start.cpu.rip) = true := by
  have mapped := entry.layout.readerValid.2 0 (by change 0 < 79; decide)
  simpa [entry.pc] using mapped

theorem setupWords {start : Invocation} (entry : Entry start) :
    (readerStart start).cpu.ms = none ∧ (readerStart start).cpu.rip = start.place.readerCode.base ∧
    (readerStart start).cpu.regs.rdi = start.place.slot 8 ∧
    (readerStart start).cpu.regs.rsi = start.place.slot 24 ∧
    (readerStart start).cpu.regs.rsp = start.place.frame ∧
    (readerStart start).cpu.regs.rbx = start.place.output ∧
    (readerStart start).cpu.mem = storeStack start.place start.cpu.mem (setupWrites start) := by
  have effect := reader_preparation_effect start.cpu entry.running (readerTarget entry)
  dsimp only at effect
  have slot0 : start.cpu.regs.rsp - 40#64 - 8#64 = start.place.frame := by
    rw [entry.stackArg]
    simp [Placement.slot, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have slot8 : start.cpu.regs.rsp - 40#64 = start.place.slot 8 := by
    rw [entry.stackArg]
    simp [Placement.slot, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have slot40 : start.cpu.regs.rsp - 8#64 = start.place.slot 40 := by
    rw [entry.stackArg]
    simp [Placement.slot, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have headerValid := entry.headerValid
  have apart := entry.stackSeparate start.place.header (by simp)
  have header8 : start.place.header.contains (start.place.header.base + 8#64) 8 := header_contains_word entry (offset := 8) (by decide)
  have header16 : start.place.header.contains (start.place.header.base + 16#64) 8 := header_contains_word entry (offset := 16) (by decide)
  rw [slot0, slot8, slot40, entry.pc, entry.headerArg, entry.outputArg] at effect
  have offsetKept := readOtherWord start.cpu.mem (value := start.cpu.regs.rbx)
    (word_separate_from_stack entry headerValid header8 apart (offset := 40) (by decide))
  rw [offsetKept, BitVec.add_comm _ start.place.header.base, entry.payloadOffset] at effect
  let saved := start.cpu.mem.writeSize .q (start.place.slot 40) start.cpu.regs.rbx
  have countKept := readOtherWord saved (value := start.place.input.base)
    (word_separate_from_stack entry headerValid header16 apart (offset := 8) (by decide))
  have countOriginal := readOtherWord start.cpu.mem (value := start.cpu.regs.rbx)
    (word_separate_from_stack entry headerValid header16 apart (offset := 40) (by decide))
  dsimp only [saved] at countKept
  rw [countKept, countOriginal] at effect
  have slot16 : start.place.slot 8 + 8#64 = start.place.slot 16 := slot_add _ 8 8
  have slot24 : start.place.slot 8 + 16#64 = start.place.slot 24 := slot_add _ 8 16
  rw [slot16, slot24] at effect
  simpa only [readerStart, readerState, Placement.readerCode, setupWrites, storeStack,
    List.foldl_cons, List.foldl_nil, Placement.slot, show BitVec.ofNat 64 0 = 0#64 by rfl,
    BitVec.add_zero, inputCount] using effect

set_option maxHeartbeats 1500000 in
theorem setupMachineFrame {start : Invocation} (entry : Entry start) :
    sameMachineFrame start.cpu (readerStart start).cpu := by
  have target := readerTarget entry
  have pc : start.cpu.rip + 18446744073709549776#64 = readerBase start.cpu.rip := by
    unfold readerBase
    rw [BitVec.sub_eq_add_neg]
    rfl
  simp [readerStart, readerState, sameMachineFrame, readerPreparation, prefixState, prefixInstructions, readerCall, step, Cpu.stopped, entry.running,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.push, Cpu.getReg, Cpu.setReg,
    Cpu.setFlags, Cpu.setRip, Cpu.readMem, Cpu.writeMem, Value.writeView, Flags.addResult, Flags.subResult,
    Flags.add, Flags.sub, Flags.fromResult, Regs.get, Regs.set, Ea.addr, Ea.offset, Size.bytes, BitVec.add_assoc,
    BitVec.sub_sub, pc, target]

private theorem locationDisjoint {start : Invocation} (entry : Entry start)
    {left right m n : Nat} (leftOK : left < 56) (rightOK : right < 56)
    (apart : left + m ≤ right ∨ right + n ≤ left) :
    (⟨start.place.slot left, m⟩ : Region).disjoint ⟨start.place.slot right, n⟩ := by
  unfold Region.disjoint
  dsimp only
  rw [stack_nat entry leftOK, stack_nat entry rightOK]
  omega

set_option maxHeartbeats 2000000 in
theorem setupLocals {start : Invocation} (entry : Entry start) :
    (readerStart start).cpu.mem.readSize .q (start.place.slot 8) = start.place.input.base ∧
    (readerStart start).cpu.mem.readSize .q (start.place.slot 16) = inputCount start ∧
    (readerStart start).cpu.mem.readSize .q start.place.frame = start.place.code + 41#64 := by
  rw [(setupWords entry).2.2.2.2.2.2]
  let saved := start.cpu.mem.writeSize .q (start.place.slot 40) start.cpu.regs.rbx
  let pointer := saved.writeSize .q (start.place.slot 8) start.place.input.base
  let count := pointer.writeSize .q (start.place.slot 16) (inputCount start)
  let all := count.writeSize .q (start.place.slot 0) (start.place.code + 41#64)
  have stored : storeStack start.place start.cpu.mem (setupWrites start) = all := rfl
  rw [stored]
  have zero : start.place.slot 0 = start.place.frame := by simp [Placement.slot]
  have ret : all.readSize .q (start.place.slot 0) = start.place.code + 41#64 :=
    readSize_writeSize_q count (start.place.slot 0) (start.place.code + 41#64)
  have atBase := congrArg (fun address => all.readSize .q address) zero.symm
  have load8Before := readOtherWord pointer (value := inputCount start)
    (stack_word_apart entry (a := 8) (b := 16) (by decide) (by decide) (by decide))
  have load8After := readOtherWord count (value := start.place.code + 41#64)
    (stack_word_apart entry (a := 8) (b := 0) (by decide) (by decide) (by decide))
  have load16 := readOtherWord count (value := start.place.code + 41#64)
    (stack_word_apart entry (a := 16) (b := 0) (by decide) (by decide) (by decide))
  exact ⟨load8After.trans (load8Before.trans (readSize_writeSize_q saved _ _)),
    load16.trans (readSize_writeSize_q pointer _ _), atBase.trans ret⟩

theorem setupPayload {start : Invocation} (entry : Entry start) {offset : Nat} {b : UInt8}
    (item : start.place.bytes[offset]? = some b) :
    (readerStart start).cpu.mem.read (start.place.input.base + BitVec.ofNat 64 offset) = b.toBitVec := by
  rw [(setupWords entry).2.2.2.2.2.2]
  refine (stack_store_outside entry (setupBounds start) ?_).trans (entry.bytes offset b item)
  intro overlap
  have byteFits := (List.getElem?_eq_some_iff.mp item).1
  have valid := entry.inputValid
  have inside := containsOffset valid (offset := offset) (width := 1)
    (by have extent := entry.inputSize; omega) (by decide)
  exact distinctAddresses (entry.stackSeparate start.place.input (by simp)) overlap inside

private theorem readerImageFits : ∀ site ∈ Snappy.ReadLength.X86_64.sites,
    site.offset + site.bytes.length ≤ 79 := by decide +kernel

theorem readerSetupImage {start : Invocation} (entry : Entry start) :
    Snappy.ReadLength.X86_64.ImageLoaded start.place.readerCode.base (readerStart start).cpu.mem := by
  intro site member
  rw [(setupWords entry).2.2.2.2.2.2]
  have unchanged := image_after_stack entry (memory := start.cpu.mem) (setupBounds start)
    (r := start.place.readerCode) entry.layout.readerValid
    (entry.stackSeparate start.place.readerCode (by simp)) site.offset site.bytes.length (readerImageFits site member)
  exact unchanged.trans (entry.readerImage site member)

set_option maxHeartbeats 2000000 in
theorem entryForReader {start : Invocation} (entry : Entry start) : callEntry (readerStart start) := by
  let p := start.place
  have stack0 : p.slot 0 = p.frame := by simp [Placement.slot]
  have roomSpan := stack_access entry (offset := 8) (width := 16) (by decide) (by decide)
  have roomResult := stack_access entry (offset := 24) (width := 16) (by decide) (by decide)
  have resultInScratch : p.scratch.contains (p.slot 24) 16 := by
    change start.place.frame.toNat ≤ (start.place.slot 24).toNat ∧
      (start.place.slot 24).toNat + 16 ≤ start.place.frame.toNat + 48
    rw [stack_nat entry (by decide)]
    omega
  have roomRet := stack_access entry (offset := 0) (width := 8) (by decide) (by decide)
  rw [stack0] at roomRet
  have wrapperValid := entry.layout.wrapperValid
  have readerValid := entry.layout.readerValid
  have continuationWithin : p.wrapperCode.contains (p.code + 41#64) 1 :=
    containsOffset wrapperValid (offset := 41) (by change 41 + 1 ≤ 143; decide) (by decide)
  obtain ⟨live, pc, spanArg, localArg, sp, _, _⟩ := setupWords entry
  obtain ⟨span, size, ret⟩ := setupLocals entry
  have savedCount : ((readerStart start).cpu.mem.readSize .q (p.slot 8 + 8#64)).toNat = p.bytes.length := by
    rw [slot_add p 8 8, size]
    exact entry.count
  have spanAligned : (p.slot 8).toNat % 8 = 0 := by
    rw [stack_nat entry (by decide)]
    have aligned := entry.stackAlign
    change (start.place.frame.toNat + 8) % 8 = 0
    omega
  have resultAligned : (p.slot 24).toNat % 8 = 0 := by
    rw [stack_nat entry (by decide)]
    have aligned := entry.stackAlign
    change (start.place.frame.toNat + 24) % 8 = 0
    omega
  refine
    { codeValid := readerValid
      descriptorValid := validSubregion entry.stackValid roomSpan
      inputValid := entry.inputValid
      outputValid := validSubregion entry.stackValid roomResult
      stackValid := validSubregion entry.stackValid roomRet
      descriptorSize := by change 16 ≤ 16; decide
      inputSize := by rw [readerStart, readerState]; exact Nat.le_of_eq entry.inputSize
      outputSize := by change 16 ≤ 16; decide
      stackSize := by change 8 ≤ 8; decide
      stackTopValid := by
        have top := entry.stackTop
        change start.place.frame.toNat + 8 < 2 ^ 64
        omega
      descriptorAlign := spanAligned
      outputAlign := resultAligned
      stackAlign := entry.stackAlign
      codeGrant := entry.mapping start.place.readerCode (by simp)
      descriptorGrant := entry.readSubregion _ roomSpan
      inputGrant := entry.readable start.place.input (by simp)
      stackGrant := entry.readSubregion _ roomRet
      outputGrant := entry.writeSubregion _ resultInScratch
      separateCode := disjointSubregions roomResult (entry.stackSeparate p.readerCode (by simp [p]))
      separateDescriptor := locationDisjoint entry (by decide) (by decide) (by decide)
      separateInput := disjointSubregions roomResult (entry.stackSeparate p.input (by simp [p]))
      separateStack := ?_
      pc := pc
      running := live
      direction := (setupMachineFrame entry).2.2.2.2.2.1.trans entry.direction
      returnCanonical := ?_
      returnOutside := ?_
      image := readerSetupImage entry
      descriptorAddress := spanArg
      outputAddress := localArg
      stackAddress := sp
      inputAddress := span
      count := savedCount
      bytes := fun _ _ item => setupPayload entry item }
  · change (⟨p.slot 24, 16⟩ : Region).disjoint ⟨p.frame, 8⟩
    rw [← stack0]
    exact locationDisjoint entry (left := 24) (right := 0) (by decide) (by decide) (by decide)
  · change canonical ((readerStart start).cpu.mem.readSize .q p.frame) = true
    rw [ret]
    exact wrapperValid.2 41 (by change 41 < 143; decide)
  · change ¬p.readerCode.contains ((readerStart start).cpu.mem.readSize .q p.frame) 1
    rw [ret]
    exact distinctAddresses entry.layout.wrapperReader continuationWithin

end Snappy.Uncompress.X86_64
