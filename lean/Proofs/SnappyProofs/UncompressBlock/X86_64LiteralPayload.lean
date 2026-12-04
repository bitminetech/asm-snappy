import SnappyProofs.UncompressBlock.X86_64PayloadCycle
import SnappyProofs.UncompressBlock.X86_64WriteTrace
import SnappyProofs.UncompressBlock.X86_64PayloadExit
import SnappyProofs.UncompressBlock.X86_64PayloadBytes

namespace Snappy.UncompressBlock.X86_64

open X86

structure LiteralWork (initial current : Cpu) (consumed : Nat) (produced pending : ByteArray) : Prop where
  live : current.ms = none
  sourceFits : consumed + pending.size ≤ sourceSize initial
  outputFits : produced.size + pending.size ≤ outputSize initial
  source : current.regs.rdx = sourceBase initial + BitVec.ofNat 64 consumed
  output : current.regs.r11 = outputBase initial + BitVec.ofNat 64 produced.size
  inputEnd : current.regs.r8 = sourceBase initial + BitVec.ofNat 64 (sourceSize initial)
  outputStart : current.regs.r9 = outputBase initial
  outputEnd : current.regs.r10 = outputBase initial + BitVec.ofNat 64 (outputSize initial)
  count : current.regs.rdi = BitVec.ofNat 64 pending.size
  written : ByteView current.mem (outputBase initial) produced
  unread : ByteView current.mem (sourceBase initial + BitVec.ofNat 64 consumed) pending
  outside : CellsUnchangedOutsideOutput initial current
  stack : current.regs.rsp = initial.regs.rsp
  initialized : InitializedOutput initial current produced.size

def literalMove (word : Bool) : PayloadMove := if word then .literalWord else .literalByte
def literalHead (pending : ByteArray) (width : Nat) : ByteArray := pending.extract 0 width
def literalTail (pending : ByteArray) (width : Nat) : ByteArray := pending.extract width pending.size

private theorem literal_head_size (pending : ByteArray) (width : Nat) (fits : width ≤ pending.size) :
    (literalHead pending width).size = width := by
  simp [literalHead, ByteArray.size_extract, Nat.min_eq_left fits]

private theorem literal_tail_size (pending : ByteArray) (width : Nat) :
    (literalTail pending width).size = pending.size - width := by
  simp [literalTail, ByteArray.size_extract]

private theorem src_literal (word : Bool) : (literalMove word).src = .rdx := by cases word <;> rfl

private theorem widthNat (word : Bool) : (literalMove word).size.bytes = if word then 8 else 1 := by
  cases word <;> rfl

private theorem width_positive (word : Bool) : 0 < (literalMove word).size.bytes := by
  cases word <;> decide

private theorem count_nat {initial : CallState} {current : Cpu} {consumed : Nat}
    {produced pending : ByteArray} (entry : CallEntry initial)
    (work : LiteralWork initial.cpu current consumed produced pending) :
    current.regs.rdi.toNat = pending.size := by
  have bound := entry.outputEnd
  have fits := work.outputFits
  rw [work.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem guard_ready {current : Cpu} {remaining : Nat} (word : Bool)
    (count : current.regs.rdi.toNat = remaining) (fits : (literalMove word).size.bytes ≤ remaining) :
    ¬ (literalMove word).skip current := by
  cases word
  · change ¬ current.regs.rdi = 0#64
    intro zero
    have positive := width_positive false
    rw [zero] at count
    change 0 = remaining at count
    omega
  · change ¬ current.regs.rdi.toNat < 8
    rw [count]
    exact Nat.not_lt.mpr fits

private theorem source_not_written {initial : CallState} (entry : CallEntry initial) {index : Nat}
    (inside : index < sourceSize initial.cpu) :
    ¬ OutputByte initial.cpu (sourceBase initial.cpu + BitVec.ofNat 64 index) := by
  intro write
  exact entry.outputSeparate _ write (.inr (.inr (.inr (.inl ⟨index, inside, rfl⟩))))

private theorem literal_next_registers (word : Bool) (current : Cpu) (scratch : Val) :
    let width := (literalMove word).stepAmount
    let next := (literalMove word).nextRegs { current with regs := current.regs.set .rax scratch }
    next.rdx = current.regs.rdx + width ∧ next.r11 = current.regs.r11 + width ∧
      next.r8 = current.regs.r8 ∧ next.r9 = current.regs.r9 ∧ next.r10 = current.regs.r10 ∧
      next.rdi = current.regs.rdi - width ∧ next.rsp = current.regs.rsp := by
  cases word <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem replay_literal_work_step {initial : CallState} {current : Cpu} {consumed : Nat}
    {produced pending : ByteArray} (entry : CallEntry initial) (word : Bool)
    (work : LiteralWork initial.cpu current consumed produced pending)
    (pc : current.rip = initial.cpu.rip + BitVec.ofNat 64 (literalMove word).guardPC)
    (fits : (literalMove word).size.bytes ≤ pending.size) :
    let width := (literalMove word).size.bytes
    ∃ final trace, trace.length = 8 ∧ Traced initial.cpu.rip trace current final ∧
      ScopedReads initial.cpu (writesSince initial.cpu current) trace ∧ metadataTrace initial.cpu trace = [] ∧ final.rip = current.rip ∧
      LiteralWork initial.cpu final (consumed + width) (produced ++ literalHead pending width)
        (literalTail pending width) := by
  let move := literalMove word
  let width := move.size.bytes
  let head := literalHead pending width
  let tail := literalTail pending width
  change width ≤ pending.size at fits
  change ∃ final trace, trace.length = 8 ∧ Traced initial.cpu.rip trace current final ∧
    ScopedReads initial.cpu (writesSince initial.cpu current) trace ∧ metadataTrace initial.cpu trace = [] ∧ final.rip = current.rip ∧ LiteralWork initial.cpu final (consumed + width) (produced ++ head) tail
  have headSize : head.size = width := literal_head_size pending width fits
  have tailSize : tail.size = pending.size - width := literal_tail_size pending width
  have sourceFits := work.sourceFits
  have outputFits := work.outputFits
  have widthFits : width < 2 ^ 64 := by have := entry.outputEnd; omega
  have targetOwned (address : Val) (written : Region current.regs.r11 width address) :
      OutputByte initial.cpu address := by
    obtain ⟨lane, inside, equal⟩ := written
    exact ⟨produced.size + lane, by omega, by rw [equal, work.output, BitVec.ofNat_add, BitVec.add_assoc]⟩
  have ready := guard_ready word (count_nat entry work) fits
  have readable (lane : Nat) (inside : lane < width) :
      move.entrySource initial.cpu (current.regs.get move.src + BitVec.ofNat 64 lane) ∨
        current.regs.get move.src + BitVec.ofNat 64 lane ∈ writesSince initial.cpu current := by
    change (literalMove word).entrySource initial.cpu (current.regs.get (literalMove word).src + BitVec.ofNat 64 lane) ∨ _
    rw [src_literal]
    have literalSource : (literalMove word).entrySource = SourceByte := by cases word <;> rfl
    rw [literalSource]
    change SourceByte initial.cpu (current.regs.rdx + BitVec.ofNat 64 lane) ∨ _
    left
    rw [work.source, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ⟨consumed + lane, by omega, rfl⟩
  obtain ⟨final, trace, count, replay, scope, metadata, returned, live, registers, mem, outside⟩ :=
    replay_payload_cycle move entry work.live pc work.outside targetOwned ready readable
  have src : move.sourceAddress current = sourceBase initial.cpu + BitVec.ofNat 64 consumed := by
    change current.regs.get (literalMove word).src = _
    rw [src_literal]
    exact work.source
  have headView : ByteView current.mem (move.sourceAddress current) head := by
    intro index inside
    change index < head.size at inside
    rw [src]
    have original : index < pending.size := by omega
    rw [work.unread index original]
    change index < (pending.extract 0 width).size at inside
    change (pending[index]'original).toBitVec = ((pending.extract 0 width)[index]'inside).toBitVec
    simp only [ByteArray.getElem_extract, Nat.zero_add]
  have byteView : ByteView (move.resultMem current) (outputBase initial.cpu) (produced ++ head) :=
    move.appends_bytes current _ produced head work.written headView headSize work.output
      (by have := entry.outputEnd; omega)
  have registerView := literal_next_registers word current (current.mem.readSize move.size (current.regs.get move.src))
  change final.rip = current.rip at returned
  refine ⟨final, trace, count, replay, scope, metadata, returned,
    ⟨live, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, outside, ?_, ?_⟩⟩
  · rw [ByteArray.size_append, headSize]
    omega
  · rw [registers, registerView.1, work.source, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  · rw [registers, registerView.2.1, work.output, ByteArray.size_append, headSize, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  · rw [registers, registerView.2.2.1]
    exact work.inputEnd
  · rw [registers, registerView.2.2.2.1]
    exact work.outputStart
  · rw [registers, registerView.2.2.2.2.1]
    exact work.outputEnd
  · rw [registers, registerView.2.2.2.2.2.1, work.count]
    change BitVec.ofNat 64 pending.size - BitVec.ofNat 64 width = _
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ widthFits fits, tailSize]
  · rw [mem]
    exact byteView
  · intro index inside
    change index < tail.size at inside
    have prior : width + index < pending.size := by omega
    have input : consumed + width + index < sourceSize initial.cpu := by omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, outside.read_eq _ (source_not_written entry input)]
    rw [← work.outside.read_eq _ (source_not_written entry input)]
    rw [Nat.add_assoc, BitVec.ofNat_add, ← BitVec.add_assoc, work.unread _ prior]
    change index < (pending.extract width pending.size).size at inside
    change (pending[width + index]'prior).toBitVec = ((pending.extract width pending.size)[index]'inside).toBitVec
    rw [ByteArray.getElem_extract]
  · rw [registers, registerView.2.2.2.2.2.2]
    exact work.stack
  · rw [ByteArray.size_append, headSize]
    apply writeN_extends_initialized (value := current.mem.readSize move.size (current.regs.get move.src)) work.outside work.initialized
    rw [mem, work.output]
    rfl

private theorem literal_parts (pending : ByteArray) (width : Nat) (fits : width ≤ pending.size) :
    pending = literalHead pending width ++ literalTail pending width := by
  simpa only [literalHead, literalTail, ByteArray.extract_zero_size] using
    (ByteArray.extract_eq_extract_append_extract (a := pending) (i := 0) (k := pending.size)
      width (by omega) fits)

private theorem LiteralWork.relocate {initial current final : Cpu} {consumed : Nat} {produced pending : ByteArray}
    (work : LiteralWork initial current consumed produced pending)
    (live : final.ms = none) (regs : final.regs = current.regs) (mem : final.mem = current.mem) :
    LiteralWork initial final consumed produced pending := by
  refine ⟨live, work.sourceFits, work.outputFits, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [regs]; exact work.source
  · rw [regs]; exact work.output
  · rw [regs]; exact work.inputEnd
  · rw [regs]; exact work.outputStart
  · rw [regs]; exact work.outputEnd
  · rw [regs]; exact work.count
  · rw [mem]; exact work.written
  · rw [mem]; exact work.unread
  · exact work.outside.relocate mem
  · rw [regs]; exact work.stack
  · exact work.initialized.relocate mem

private theorem LiteralWork.done {initial final : Cpu} {consumed : Nat} {produced : ByteArray}
    (work : LiteralWork initial final consumed produced ByteArray.empty)
    (pc : final.rip = initial.rip + 23#64) : LoopEntry initial final consumed produced := by
  refine ⟨pc, work.live, ?_, ?_, work.source, work.inputEnd, work.outputStart, work.outputEnd,
    work.output, work.written, work.outside, work.stack, work.initialized⟩
  · simpa using work.sourceFits
  · simpa using work.outputFits

private theorem literal_join {initial final : Cpu} {consumed width : Nat} {produced pending : ByteArray}
    (fits : width ≤ pending.size)
    (tail : LoopEntry initial final (consumed + width + (literalTail pending width).size)
      ((produced ++ literalHead pending width) ++ literalTail pending width)) :
    LoopEntry initial final (consumed + pending.size) (produced ++ pending) := by
  have lengths : width + (literalTail pending width).size = pending.size := by
    rw [literal_tail_size]
    omega
  rw [Nat.add_assoc, lengths, ByteArray.append_assoc, ← literal_parts pending width fits] at tail
  exact tail

private theorem image_literal {initial : CallState} {current : Cpu} {consumed : Nat} {produced pending : ByteArray}
    (entry : CallEntry initial) (work : LiteralWork initial.cpu current consumed produced pending) :
    ImageLoaded initial.cpu.rip current.mem :=
  image_kept entry.code work.outside
    (fun address writable fetched => entry.outputSeparate address writable (.inl fetched))

theorem replay_byte_literal {initial : CallState} (entry : CallEntry initial)
    (remaining : Nat) {current : Cpu} {consumed : Nat} {produced pending : ByteArray}
    (count : pending.size = remaining) (work : LiteralWork initial.cpu current consumed produced pending)
    (pc : current.rip = initial.cpu.rip + 162#64) :
    ∃ final trace, trace.length ≤ 8 * remaining + 3 ∧ Traced initial.cpu.rip trace current final ∧
      ScopedReads initial.cpu (writesSince initial.cpu current) trace ∧ metadataTrace initial.cpu trace = [] ∧ LoopEntry initial.cpu final (consumed + pending.size) (produced ++ pending) := by
  induction remaining generalizing current consumed produced pending with
  | zero =>
    obtain rfl : pending = ByteArray.empty := ByteArray.size_eq_zero_iff.mp count
    have loaded := image_literal entry work
    obtain ⟨checked, tests, numTests, first, firstFree, jumpPC, sameRegs, sameMem, checkedLive⟩ :=
      replay_payload_guard .literalByte entry loaded work.live pc
    have zero : PayloadMove.literalByte.skip current := by
      change current.regs.rdi = 0#64
      rw [work.count]
      rfl
    rw [ite_eq_left zero] at jumpPC
    obtain ⟨final, jumps, numJumps, second, secondFree, effect⟩ :=
      replay_literal_payload_exit entry (sameMem.symm ▸ loaded) checkedLive jumpPC
    have checkedWork := work.relocate checkedLive sameRegs sameMem
    have result : LoopEntry initial.cpu final consumed produced := by
      rw [effect]
      have relocated : LiteralWork initial.cpu { checked with rip := initial.cpu.rip + 23#64 }
          consumed produced ByteArray.empty := checkedWork.relocate checkedLive rfl rfl
      exact relocated.done rfl
    exact ⟨final, tests ++ jumps, by simp [numTests, numJumps], first.append second,
      (firstFree.append secondFree).scopedReads _,
      (firstFree.append secondFree).metadata_none _, by simpa only [ByteArray.size_empty, Nat.add_zero, ByteArray.append_empty] using result⟩
  | succ remaining ih =>
    have fits : 1 ≤ pending.size := by omega
    obtain ⟨next, stepTrace, stepCount, moved, firstScope, firstMetadata, pcBack, nextWork⟩ :=
      replay_literal_work_step entry false work pc fits
    change LiteralWork initial.cpu next (consumed + 1) (produced ++ literalHead pending 1)
      (literalTail pending 1) at nextWork
    have nextCount : (literalTail pending 1).size = remaining := by rw [literal_tail_size, count]; omega
    obtain ⟨final, tail, tailBound, replay, restScope, restMetadata, result⟩ := ih nextCount nextWork (pcBack.trans pc)
    refine ⟨final, stepTrace ++ tail, ?_, moved.append replay,
      scopes_append work.outside moved firstScope restScope,
      by simp [metadataTrace_append, firstMetadata, restMetadata], literal_join fits result⟩
    rw [List.length_append, stepCount]
    omega

theorem replay_wide_literal {initial : CallState} (entry : CallEntry initial)
    (remaining : Nat) {current : Cpu} {consumed : Nat} {produced pending : ByteArray}
    (count : pending.size = remaining) (work : LiteralWork initial.cpu current consumed produced pending)
    (pc : current.rip = initial.cpu.rip + 136#64) :
    ∃ final trace, trace.length ≤ 8 * remaining + 5 ∧ Traced initial.cpu.rip trace current final ∧
      ScopedReads initial.cpu (writesSince initial.cpu current) trace ∧ metadataTrace initial.cpu trace = [] ∧ LoopEntry initial.cpu final (consumed + pending.size) (produced ++ pending) := by
  induction remaining using Nat.strongRecOn generalizing current consumed produced pending with
  | ind remaining ih =>
    by_cases short : remaining < 8
    · obtain ⟨checked, tests, numTests, first, firstFree, bytePC, sameRegs, sameMem, checkedLive⟩ :=
        replay_payload_guard .literalWord entry (image_literal entry work) work.live pc
      have skip : PayloadMove.literalWord.skip current := by
        change current.regs.rdi.toNat < 8
        rw [count_nat entry work, count]
        exact short
      rw [ite_eq_left skip] at bytePC
      obtain ⟨final, bytes, bound, second, secondScope, secondMetadata, result⟩ :=
        replay_byte_literal entry remaining count (work.relocate checkedLive sameRegs sameMem) bytePC
      refine ⟨final, tests ++ bytes, ?_, first.append second,
        scopes_append work.outside first (firstFree.scopedReads _) secondScope, by simp [metadataTrace_append, firstFree.metadata_none, secondMetadata], result⟩
      rw [List.length_append, numTests]
      omega
    · have fits : 8 ≤ pending.size := by omega
      obtain ⟨next, firstTrace, firstCount, moved, firstScope, firstMetadata, pcBack, nextWork⟩ :=
        replay_literal_work_step entry true work pc fits
      change LiteralWork initial.cpu next (consumed + 8) (produced ++ literalHead pending 8)
        (literalTail pending 8) at nextWork
      have restCount : (literalTail pending 8).size = remaining - 8 := by rw [literal_tail_size, count]
      obtain ⟨final, secondTrace, bound, replay, restScope, restMetadata, result⟩ :=
        ih (remaining - 8) (by omega) restCount nextWork (pcBack.trans pc)
      refine ⟨final, firstTrace ++ secondTrace, ?_, moved.append replay,
      scopes_append work.outside moved firstScope restScope,
      by simp [metadataTrace_append, firstMetadata, restMetadata], literal_join fits result⟩
      rw [List.length_append, firstCount]
      omega


end Snappy.UncompressBlock.X86_64
