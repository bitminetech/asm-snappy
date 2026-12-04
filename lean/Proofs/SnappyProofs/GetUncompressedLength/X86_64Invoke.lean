import SnappyProofs.GetUncompressedLength.X86_64Stack
import SnappyProofs.GetUncompressedLength.X86_64Prefix

namespace Snappy.GetUncompressedLength.X86_64

open X86
open Snappy.ReadLength.X86_64 (CallState Region Site callEntry containsOffset distinctAddresses)

def readerStart (start : Invocation) : CallState :=
  ⟨⟨start.place.readerCode.base, ⟨start.place.stackAt 8, 16⟩, start.place.payload,
    ⟨start.place.stackAt 24, 16⟩, ⟨start.place.stack.base, 8⟩, start.place.bytes⟩,
    start.grants, beforeReadLength start.cpu⟩

def inputCount (start : Invocation) : Val := start.cpu.mem.readSize .q (start.place.header.base + 16#64)

def setupWrites (start : Invocation) : List (Nat × Val) :=
  [(40, start.cpu.regs.rbx), (8, start.place.payload.base), (16, inputCount start), (0, start.place.code + 41#64)]

theorem setupBounds (start : Invocation) : ∀ row ∈ setupWrites start, row.1 + 8 ≤ 56 := by
  intro row member
  simp only [setupWrites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> simp

theorem headerWord {start : Invocation} (entry : Entry start) {offset : Nat} (fits : offset + 8 ≤ 24) :
    start.place.header.contains (start.place.header.base + BitVec.ofNat 64 offset) 8 :=
  containsOffset (entry.valid _ (by simp)) (Nat.le_trans fits entry.headerSize) (by decide)

private theorem readerTarget {start : Invocation} (entry : Entry start) :
    canonical (start.cpu.rip + readerDelta) = true := by
  have h := (entry.valid start.place.readerCode (by simp)).2 0 (by change 0 < 79; decide)
  simpa [entry.pc, Placement.readerCode] using h

theorem setupWords {start : Invocation} (entry : Entry start) :
    (readerStart start).cpu.ms = none ∧ (readerStart start).cpu.rip = start.place.readerCode.base ∧
    (readerStart start).cpu.regs.rdi = start.place.stackAt 8 ∧
    (readerStart start).cpu.regs.rsi = start.place.stackAt 24 ∧
    (readerStart start).cpu.regs.rsp = start.place.stack.base ∧
    (readerStart start).cpu.regs.rbx = start.place.output.base ∧
    (readerStart start).cpu.mem = storeStack start.place start.cpu.mem (setupWrites start) := by
  have effect := beforeReadLength_effect start.cpu entry.running (readerTarget entry)
  dsimp only at effect
  have slot0 : start.cpu.regs.rsp - 40#64 - 8#64 = start.place.stack.base := by
    rw [entry.stackArg]
    simp [Placement.stackAt, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have slot8 : start.cpu.regs.rsp - 40#64 = start.place.stackAt 8 := by
    rw [entry.stackArg]
    simp [Placement.stackAt, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have slot40 : start.cpu.regs.rsp - 8#64 = start.place.stackAt 40 := by
    rw [entry.stackArg]
    simp [Placement.stackAt, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have headerValid := entry.valid start.place.header (by simp)
  have apart := entry.stackSeparate start.place.header (by simp)
  have header8 : start.place.header.contains (start.place.header.base + 8#64) 8 := headerWord entry (offset := 8) (by decide)
  have header16 : start.place.header.contains (start.place.header.base + 16#64) 8 := headerWord entry (offset := 16) (by decide)
  rw [slot0, slot8, slot40, entry.pc, entry.headerArg, entry.outputArg] at effect
  have offsetKept := readOtherWord start.cpu.mem (value := start.cpu.regs.rbx)
    (wordOutsideStack entry headerValid header8 apart (offset := 40) (by decide))
  rw [offsetKept, BitVec.add_comm _ start.place.header.base, entry.payloadOffset] at effect
  let saved := start.cpu.mem.writeSize .q (start.place.stackAt 40) start.cpu.regs.rbx
  have countKept := readOtherWord saved (value := start.place.payload.base)
    (wordOutsideStack entry headerValid header16 apart (offset := 8) (by decide))
  have countOriginal := readOtherWord start.cpu.mem (value := start.cpu.regs.rbx)
    (wordOutsideStack entry headerValid header16 apart (offset := 40) (by decide))
  dsimp only [saved] at countKept
  rw [countKept, countOriginal] at effect
  have slot16 : start.place.stackAt 8 + 8#64 = start.place.stackAt 16 := stackAt_add _ 8 8
  have slot24 : start.place.stackAt 8 + 16#64 = start.place.stackAt 24 := stackAt_add _ 8 16
  rw [slot16, slot24] at effect
  simpa only [readerStart, Placement.readerCode, readerDelta, setupWrites, storeStack,
    List.foldl_cons, List.foldl_nil, Placement.stackAt, show BitVec.ofNat 64 0 = 0#64 by rfl,
    BitVec.add_zero, inputCount] using effect

def sameMachineFrame (initial final : Cpu) : Prop :=
  final.regs.rbp = initial.regs.rbp ∧ final.regs.r12 = initial.regs.r12 ∧
  final.regs.r13 = initial.regs.r13 ∧ final.regs.r14 = initial.regs.r14 ∧ final.regs.r15 = initial.regs.r15 ∧
  final.flags.df = initial.flags.df ∧ final.xmm = initial.xmm ∧ final.mmx = initial.mmx ∧
  final.mxcsr = initial.mxcsr ∧ final.fsBase = initial.fsBase ∧ final.gsBase = initial.gsBase

theorem sameMachineFrame.trans {first second third : Cpu} (ab : sameMachineFrame first second)
    (bc : sameMachineFrame second third) : sameMachineFrame first third := by
  obtain ⟨p, a, b, c, d, dir, xmm, mmx, csr, fs, gs⟩ := ab
  obtain ⟨p', a', b', c', d', dir', xmm', mmx', csr', fs', gs'⟩ := bc
  exact ⟨p'.trans p, a'.trans a, b'.trans b, c'.trans c, d'.trans d, dir'.trans dir,
    xmm'.trans xmm, mmx'.trans mmx, csr'.trans csr, fs'.trans fs, gs'.trans gs⟩

set_option maxHeartbeats 1500000 in
theorem setupMachineFrame {start : Invocation} (entry : Entry start) :
    sameMachineFrame start.cpu (readerStart start).cpu := by
  have target : canonical (start.cpu.rip + 0xfffffffffffff910#64) = true := readerTarget entry
  simp [readerStart, sameMachineFrame, beforeReadLength, step, Cpu.stopped, entry.running,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.push, Cpu.getReg, Cpu.setReg,
    Cpu.setFlags, Cpu.setRip, Cpu.readMem, Cpu.writeMem, Value.writeView, Flags.addResult, Flags.subResult,
    Flags.add, Flags.sub, Flags.fromResult, Regs.get, Regs.set, prefixOperand, Ea.addr, Ea.offset, Size.bytes, BitVec.add_assoc,
    BitVec.sub_sub, target]

private theorem locationDisjoint {start : Invocation} (entry : Entry start)
    {left right m n : Nat} (leftOK : left < 56) (rightOK : right < 56)
    (apart : left + m ≤ right ∨ right + n ≤ left) :
    (⟨start.place.stackAt left, m⟩ : Region).disjoint ⟨start.place.stackAt right, n⟩ := by
  unfold Region.disjoint
  dsimp only
  rw [stackAtNat entry leftOK, stackAtNat entry rightOK]
  omega

theorem stackWordsDisjoint {start : Invocation} (entry : Entry start) {left right : Nat}
    (leftFits : left + 8 ≤ 56) (rightFits : right + 8 ≤ 56)
    (apart : left + 8 ≤ right ∨ right + 8 ≤ left) :
    WordDisjoint (start.place.stackAt left) (start.place.stackAt right) := by
  intro i hi j hj same
  rw [stackAt_add, stackAt_add] at same
  have addresses := congrArg BitVec.toNat same
  rw [stackAtNat entry (by omega), stackAtNat entry (by omega)] at addresses
  omega

set_option maxHeartbeats 2000000 in
theorem setupLocals {start : Invocation} (entry : Entry start) :
    (readerStart start).cpu.mem.readSize .q (start.place.stackAt 8) = start.place.payload.base ∧
    (readerStart start).cpu.mem.readSize .q (start.place.stackAt 16) = inputCount start ∧
    (readerStart start).cpu.mem.readSize .q start.place.stack.base = start.place.code + 41#64 := by
  rw [(setupWords entry).2.2.2.2.2.2]
  let saved := start.cpu.mem.writeSize .q (start.place.stackAt 40) start.cpu.regs.rbx
  let pointer := saved.writeSize .q (start.place.stackAt 8) start.place.payload.base
  let count := pointer.writeSize .q (start.place.stackAt 16) (inputCount start)
  let all := count.writeSize .q (start.place.stackAt 0) (start.place.code + 41#64)
  have stored : storeStack start.place start.cpu.mem (setupWrites start) = all := rfl
  rw [stored]
  have zero : start.place.stackAt 0 = start.place.stack.base := by simp [Placement.stackAt]
  have ret : all.readSize .q (start.place.stackAt 0) = start.place.code + 41#64 :=
    readSize_writeSize_q count (start.place.stackAt 0) (start.place.code + 41#64)
  have atBase := congrArg (fun address => all.readSize .q address) zero.symm
  have load8Before := readOtherWord pointer (value := inputCount start)
    (stackWordsDisjoint entry (left := 8) (right := 16) (by decide) (by decide) (by decide))
  have load8After := readOtherWord count (value := start.place.code + 41#64)
    (stackWordsDisjoint entry (left := 8) (right := 0) (by decide) (by decide) (by decide))
  have load16 := readOtherWord count (value := start.place.code + 41#64)
    (stackWordsDisjoint entry (left := 16) (right := 0) (by decide) (by decide) (by decide))
  exact ⟨load8After.trans (load8Before.trans (readSize_writeSize_q saved _ _)),
    load16.trans (readSize_writeSize_q pointer _ _), atBase.trans ret⟩

theorem setupPayload {start : Invocation} (entry : Entry start) {offset : Nat} {b : UInt8}
    (item : start.place.bytes[offset]? = some b) :
    (readerStart start).cpu.mem.read (start.place.payload.base + BitVec.ofNat 64 offset) = b.toBitVec := by
  rw [(setupWords entry).2.2.2.2.2.2]
  refine (storedOutside entry (setupBounds start) _ ?_).trans (entry.bytes offset b item)
  intro overlap
  have byteFits := (List.getElem?_eq_some_iff.mp item).1
  have valid := entry.valid start.place.payload (by simp)
  have inside := containsOffset valid (offset := offset) (width := 1)
    (by have extent := entry.payloadSize; omega) (by decide)
  exact distinctAddresses (entry.stackSeparate start.place.payload (by simp)) overlap inside

theorem imageBytesAfterStack {start : Invocation} (entry : Entry start) {writes : List (Nat × Val)}
    (bounded : ∀ row ∈ writes, row.1 + 8 ≤ 56) {r : Region} (valid : r.valid) (apart : start.place.stack.disjoint r)
    (site : Site) (fits : site.offset + site.bytes.length ≤ r.size) :
    Site.bytesAt (storeStack start.place start.cpu.mem writes) (r.base + BitVec.ofNat 64 site.offset) site.bytes.length =
      Site.bytesAt start.cpu.mem (r.base + BitVec.ofNat 64 site.offset) site.bytes.length := by
  unfold Site.bytesAt
  apply List.map_congr_left
  intro index position
  have range := List.mem_range.mp position
  congr 1
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply storedOutside entry bounded
  intro overlap
  exact distinctAddresses apart overlap (containsOffset valid (by omega) (by decide))

private theorem readerImageFits : ∀ site ∈ Snappy.ReadLength.X86_64.sites,
    site.offset + site.bytes.length ≤ 79 := by decide +kernel

theorem readerSetupImage {start : Invocation} (entry : Entry start) :
    Snappy.ReadLength.X86_64.ImageLoaded start.place.readerCode.base (readerStart start).cpu.mem := by
  intro site member
  rw [(setupWords entry).2.2.2.2.2.2]
  rw [imageBytesAfterStack entry (setupBounds start) (entry.valid start.place.readerCode (by simp))
    (entry.stackSeparate start.place.readerCode (by simp)) site (readerImageFits site member)]
  exact entry.readerImage site member

theorem entryForReader {start : Invocation} (entry : Entry start) : callEntry (readerStart start) := by
  let p := start.place
  have stack0 : p.stackAt 0 = p.stack.base := by simp [Placement.stackAt]
  have roomSpan := stackAccess entry (offset := 8) (width := 16) (by decide) (by decide)
  have roomResult := stackAccess entry (offset := 24) (width := 16) (by decide) (by decide)
  have roomRet := stackAccess entry (offset := 0) (width := 8) (by decide) (by decide)
  rw [stack0] at roomRet
  have wrapperValid := entry.valid p.wrapperCode (by simp [p])
  have readerValid := entry.valid p.readerCode (by simp [p])
  have continuationWithin : p.wrapperCode.contains (p.code + 41#64) 1 :=
    containsOffset wrapperValid (offset := 41) (by change 41 + 1 ≤ 60; decide) (by decide)
  obtain ⟨live, pc, spanArg, localArg, sp, _, _⟩ := setupWords entry
  obtain ⟨span, size, ret⟩ := setupLocals entry
  have savedCount : ((readerStart start).cpu.mem.readSize .q (p.stackAt 8 + 8#64)).toNat = p.bytes.length := by
    rw [stackAt_add p 8 8, size]
    exact entry.count
  have spanAligned : (p.stackAt 8).toNat % 8 = 0 := by
    rw [stackAtNat entry (by decide)]
    have aligned := entry.stackAlign
    change (start.place.stack.base.toNat + 8) % 8 = 0
    omega
  have resultAligned : (p.stackAt 24).toNat % 8 = 0 := by
    rw [stackAtNat entry (by decide)]
    have aligned := entry.stackAlign
    change (start.place.stack.base.toNat + 24) % 8 = 0
    omega
  refine
    { codeValid := readerValid
      descriptorValid := validSubregion (frameValid entry) roomSpan
      inputValid := entry.valid _ (by simp [readerStart])
      outputValid := validSubregion (frameValid entry) roomResult
      stackValid := validSubregion (frameValid entry) roomRet
      descriptorSize := by change 16 ≤ 16; decide
      inputSize := entry.payloadSize
      outputSize := by change 16 ≤ 16; decide
      stackSize := by change 8 ≤ 8; decide
      stackTopValid := by
        have top := entry.stackTop
        change start.place.stack.base.toNat + 8 < 2 ^ 64
        omega
      descriptorAlign := spanAligned
      outputAlign := resultAligned
      stackAlign := entry.stackAlign
      codeGrant := entry.codeGrant.2
      descriptorGrant := entry.readSubregion _ roomSpan
      inputGrant := entry.payloadGrant
      stackGrant := entry.readSubregion _ roomRet
      outputGrant := entry.writeSubregion _ roomResult
      separateCode := disjointSubregions roomResult (entry.stackSeparate p.readerCode (by simp [p]))
      separateDescriptor := locationDisjoint entry (by decide) (by decide) (by decide)
      separateInput := disjointSubregions roomResult (entry.stackSeparate p.payload (by simp [p]))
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
  · change (⟨p.stackAt 24, 16⟩ : Region).disjoint ⟨p.stack.base, 8⟩
    rw [← stack0]
    exact locationDisjoint entry (left := 24) (right := 0) (by decide) (by decide) (by decide)
  · change canonical ((readerStart start).cpu.mem.readSize .q p.stack.base) = true
    rw [ret]
    exact wrapperValid.2 41 (by change 41 < 60; decide)
  · change ¬p.readerCode.contains ((readerStart start).cpu.mem.readSize .q p.stack.base) 1
    rw [ret]
    exact distinctAddresses entry.codeSeparate continuationWithin

end Snappy.GetUncompressedLength.X86_64
