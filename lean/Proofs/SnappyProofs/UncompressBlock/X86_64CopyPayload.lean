import SnappyProofs.UncompressBlock.X86_64PayloadCycle
import SnappyProofs.UncompressBlock.X86_64WriteTrace
import SnappyProofs.UncompressBlock.X86_64PayloadBytes

namespace Snappy.UncompressBlock.X86_64

open X86
open EthLib.Networking.Snappy

structure CopyWork (initial current : Cpu) (consumed : Nat) (produced : ByteArray)
    (offset remaining : Nat) : Prop where
  live : current.ms = none
  sourceFits : consumed ≤ sourceSize initial
  outputFits : produced.size + remaining ≤ outputSize initial
  offsetPositive : 0 < offset
  offsetFits : offset ≤ produced.size
  source : current.regs.rdx = sourceBase initial + BitVec.ofNat 64 consumed
  output : current.regs.r11 = outputBase initial + BitVec.ofNat 64 produced.size
  inputEnd : current.regs.r8 = sourceBase initial + BitVec.ofNat 64 (sourceSize initial)
  outputStart : current.regs.r9 = outputBase initial
  outputEnd : current.regs.r10 = outputBase initial + BitVec.ofNat 64 (outputSize initial)
  count : current.regs.rdi = BitVec.ofNat 64 remaining
  matchSource : current.regs.rcx = outputBase initial + BitVec.ofNat 64 (produced.size - offset)
  written : ByteView current.mem (outputBase initial) produced
  outside : CellsUnchangedOutsideOutput initial current
  stack : current.regs.rsp = initial.regs.rsp
  initialized : InitializedOutput initial current produced.size

def copyMove (word : Bool) : PayloadMove := if word then .copyWord else .copyByte

private theorem count_nat {initial : CallState} {current : Cpu} {consumed offset remaining : Nat}
    {produced : ByteArray} (entry : CallEntry initial)
    (work : CopyWork initial.cpu current consumed produced offset remaining) :
    current.regs.rdi.toNat = remaining := by
  have bound := entry.outputEnd
  have fits := work.outputFits
  rw [work.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem guard_ready {current : Cpu} {remaining : Nat} (word : Bool)
    (count : current.regs.rdi.toNat = remaining) (fits : (copyMove word).size.bytes ≤ remaining) :
    ¬ (copyMove word).skip current := by
  cases word
  · change ¬ current.regs.rdi = 0#64
    intro zero
    change 1 ≤ remaining at fits
    rw [zero] at count
    change 0 = remaining at count
    omega
  · change ¬ current.regs.rdi.toNat < 8
    rw [count]
    exact Nat.not_lt.mpr fits

private theorem copy_next_registers (word : Bool) (current : Cpu) (scratch : Val) :
    let width := (copyMove word).stepAmount
    let next := (copyMove word).nextRegs { current with regs := current.regs.set .rax scratch }
    next.rdx = current.regs.rdx ∧ next.rcx = current.regs.rcx + width ∧
      next.r11 = current.regs.r11 + width ∧ next.r8 = current.regs.r8 ∧ next.r9 = current.regs.r9 ∧
      next.r10 = current.regs.r10 ∧ next.rdi = current.regs.rdi - width ∧ next.rsp = current.regs.rsp := by
  cases word <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem replay_copy_work_step {initial : CallState} {current : Cpu} {consumed offset remaining : Nat}
    {produced : ByteArray} (entry : CallEntry initial) (word : Bool)
    (work : CopyWork initial.cpu current consumed produced offset remaining)
    (pc : current.rip = initial.cpu.rip + BitVec.ofNat 64 (copyMove word).guardPC)
    (fits : (copyMove word).size.bytes ≤ remaining)
    (prefixFits : (copyMove word).size.bytes ≤ offset) :
    let width := (copyMove word).size.bytes
    ∃ final trace decoded, trace.length = 8 ∧ Traced initial.cpu.rip trace current final ∧
      ScopedReads initial.cpu (writesSince initial.cpu current) trace ∧ metadataTrace initial.cpu trace = [] ∧ final.rip = current.rip ∧ copyBytes produced offset width = .ok decoded ∧
      CopyWork initial.cpu final consumed decoded offset (remaining - width) := by
  let move := copyMove word
  let width := move.size.bytes
  change width ≤ remaining at fits
  change width ≤ offset at prefixFits
  change ∃ final trace decoded, trace.length = 8 ∧ Traced initial.cpu.rip trace current final ∧
    ScopedReads initial.cpu (writesSince initial.cpu current) trace ∧ metadataTrace initial.cpu trace = [] ∧ final.rip = current.rip ∧ copyBytes produced offset width = .ok decoded ∧
    CopyWork initial.cpu final consumed decoded offset (remaining - width)
  have outputFits := work.outputFits
  have offsetFits := work.offsetFits
  have widthFits : width < 2 ^ 64 := by have := entry.outputEnd; omega
  have targetOwned (address : Val) (written : Region current.regs.r11 width address) :
      OutputByte initial.cpu address := by
    obtain ⟨lane, inside, equal⟩ := written
    exact ⟨produced.size + lane, by omega, by rw [equal, work.output, BitVec.ofNat_add, BitVec.add_assoc]⟩
  have ready := guard_ready word (count_nat entry work) fits
  have readable (lane : Nat) (inside : lane < width) :
      move.entrySource initial.cpu (current.regs.get move.src + BitVec.ofNat 64 lane) ∨
        current.regs.get move.src + BitVec.ofNat 64 lane ∈ writesSince initial.cpu current := by
    right
    have getSrc : (copyMove word).src = .rcx := by cases word <;> rfl
    change current.regs.get (copyMove word).src + BitVec.ofNat 64 lane ∈ _
    rw [getSrc]
    change current.regs.rcx + BitVec.ofNat 64 lane ∈ _
    rw [work.matchSource, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact work.initialized (produced.size - offset + lane) (by omega)
  obtain ⟨final, trace, count, replay, scope, metadata, returned, live, registers, mem, outside⟩ :=
    replay_payload_cycle move entry work.live pc work.outside targetOwned ready readable
  have src : move.sourceAddress current = outputBase initial.cpu + BitVec.ofNat 64 (produced.size - offset) := by
    have getSrc : (copyMove word).src = .rcx := by cases word <;> rfl
    change current.regs.get (copyMove word).src = _
    rw [getSrc]
    exact work.matchSource
  obtain ⟨decoded, copied, initialBytes⟩ := move.copy_matches_ethlib current _ produced offset
    work.written work.offsetPositive work.offsetFits prefixFits work.output src (by have := entry.outputEnd; omega)
  obtain ⟨other, exactCopy, size⟩ := copyBytes_exact_length produced offset width work.offsetPositive work.offsetFits
  have same := Except.ok.inj (exactCopy.symm.trans copied)
  have copiedSize : decoded.size = produced.size + width := same ▸ size
  have registerView := copy_next_registers word current (current.mem.readSize move.size (current.regs.get move.src))
  refine ⟨final, trace, decoded, count, replay, scope, metadata, returned, copied,
    ⟨live, work.sourceFits, by omega, work.offsetPositive, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, outside, ?_, ?_⟩⟩
  · rw [registers, registerView.1]
    exact work.source
  · rw [registers, registerView.2.2.1, work.output, copiedSize, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  · rw [registers, registerView.2.2.2.1]
    exact work.inputEnd
  · rw [registers, registerView.2.2.2.2.1]
    exact work.outputStart
  · rw [registers, registerView.2.2.2.2.2.1]
    exact work.outputEnd
  · rw [registers, registerView.2.2.2.2.2.2.1, work.count]
    change BitVec.ofNat 64 remaining - BitVec.ofNat 64 width = _
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ widthFits fits]
  · have shifted : decoded.size - offset = produced.size - offset + width := by omega
    rw [registers, registerView.2.1, work.matchSource, shifted, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  · rw [mem]
    exact initialBytes
  · rw [registers, registerView.2.2.2.2.2.2.2]
    exact work.stack
  · rw [copiedSize]
    apply writeN_extends_initialized (value := current.mem.readSize move.size (current.regs.get move.src)) work.outside work.initialized
    rw [mem, work.output]
    rfl

private theorem CopyWork.relocate {initial current final : Cpu} {consumed offset remaining : Nat}
    {produced : ByteArray} (work : CopyWork initial current consumed produced offset remaining)
    (live : final.ms = none) (regs : final.regs = current.regs) (mem : final.mem = current.mem) :
    CopyWork initial final consumed produced offset remaining := by
  refine ⟨live, work.sourceFits, work.outputFits, work.offsetPositive, work.offsetFits,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [regs]; exact work.source
  · rw [regs]; exact work.output
  · rw [regs]; exact work.inputEnd
  · rw [regs]; exact work.outputStart
  · rw [regs]; exact work.outputEnd
  · rw [regs]; exact work.count
  · rw [regs]; exact work.matchSource
  · rw [mem]; exact work.written
  · exact work.outside.relocate mem
  · rw [regs]; exact work.stack
  · exact work.initialized.relocate mem

private theorem CopyWork.done {initial final : Cpu} {consumed offset : Nat} {produced : ByteArray}
    (work : CopyWork initial final consumed produced offset 0)
    (pc : final.rip = initial.rip + 23#64) : LoopEntry initial final consumed produced := by
  refine ⟨pc, work.live, work.sourceFits, ?_, work.source, work.inputEnd, work.outputStart, work.outputEnd,
    work.output, work.written, work.outside, work.stack, work.initialized⟩
  simpa using work.outputFits

private theorem image_copy {initial : CallState} {current : Cpu} {consumed offset remaining : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (work : CopyWork initial.cpu current consumed produced offset remaining) :
    ImageLoaded initial.cpu.rip current.mem :=
  image_kept entry.code work.outside
    (fun address writable fetched => entry.outputSeparate address writable (.inl fetched))

theorem replay_byte_copy {initial : CallState} (entry : CallEntry initial)
    (remaining : Nat) {current : Cpu} {consumed offset : Nat} {produced : ByteArray}
    (work : CopyWork initial.cpu current consumed produced offset remaining)
    (pc : current.rip = initial.cpu.rip + 345#64) :
    ∃ final trace decoded, trace.length ≤ 8 * remaining + 2 ∧ Traced initial.cpu.rip trace current final ∧
      ScopedReads initial.cpu (writesSince initial.cpu current) trace ∧ metadataTrace initial.cpu trace = [] ∧ copyBytes produced offset remaining = .ok decoded ∧ LoopEntry initial.cpu final consumed decoded := by
  induction remaining generalizing current produced with
  | zero =>
    have loaded := image_copy entry work
    obtain ⟨final, trace, num, replay, free, pcFinal, regs, memory, live⟩ :=
      replay_payload_guard .copyByte entry loaded work.live pc
    have empty : PayloadMove.copyByte.skip current := by
      change current.regs.rdi = 0#64
      rw [work.count]
    rw [ite_eq_left empty] at pcFinal
    exact ⟨final, trace, produced, by simp [num], replay, free.scopedReads _, free.metadata_none _, rfl, (work.relocate live regs memory).done pcFinal⟩
  | succ remaining ih =>
    have fits : 1 ≤ remaining + 1 := by omega
    obtain ⟨next, first, nextOutput, firstCount, replay, firstScope, firstMetadata, pcBack, one, nextWork⟩ :=
      replay_copy_work_step entry false work pc fits work.offsetPositive
    change CopyWork initial.cpu next consumed nextOutput offset (remaining + 1 - 1) at nextWork
    have nextReady : CopyWork initial.cpu next consumed nextOutput offset remaining := by
      simpa only [Nat.add_sub_cancel] using nextWork
    obtain ⟨final, tail, decoded, bound, more, restScope, restMetadata, rest, result⟩ := ih nextReady (pcBack.trans pc)
    change copyBytes produced offset 1 = .ok nextOutput at one
    have exactCopy : copyBytes produced offset (remaining + 1) = .ok decoded := by
      rw [Nat.add_comm remaining 1, copyBytes_split, one]
      exact rest
    refine ⟨final, first ++ tail, decoded, ?_, replay.append more,
      scopes_append work.outside replay firstScope restScope,
      by simp [metadataTrace_append, firstMetadata, restMetadata], exactCopy, result⟩
    rw [List.length_append, firstCount]
    omega

theorem replay_wide_copy {initial : CallState} (entry : CallEntry initial)
    (remaining : Nat) {current : Cpu} {consumed offset : Nat} {produced : ByteArray}
    (work : CopyWork initial.cpu current consumed produced offset remaining) (offsetWide : 8 ≤ offset)
    (pc : current.rip = initial.cpu.rip + 319#64) :
    ∃ final trace decoded, trace.length ≤ 8 * remaining + 4 ∧ Traced initial.cpu.rip trace current final ∧
      ScopedReads initial.cpu (writesSince initial.cpu current) trace ∧ metadataTrace initial.cpu trace = [] ∧ copyBytes produced offset remaining = .ok decoded ∧ LoopEntry initial.cpu final consumed decoded := by
  induction remaining using Nat.strongRecOn generalizing current produced with
  | ind remaining ih =>
    by_cases short : remaining < 8
    · obtain ⟨checked, tests, numTests, first, firstFree, bytePC, sameRegs, sameMem, checkedLive⟩ :=
        replay_payload_guard .copyWord entry (image_copy entry work) work.live pc
      have skip : PayloadMove.copyWord.skip current := by
        change current.regs.rdi.toNat < 8
        rw [count_nat entry work]
        exact short
      rw [ite_eq_left skip] at bytePC
      obtain ⟨final, bytes, decoded, bound, second, secondScope, secondMetadata, copied, result⟩ :=
        replay_byte_copy entry remaining (work.relocate checkedLive sameRegs sameMem) bytePC
      refine ⟨final, tests ++ bytes, decoded, ?_, first.append second,
        scopes_append work.outside first (firstFree.scopedReads _) secondScope,
        by simp [metadataTrace_append, firstFree.metadata_none, secondMetadata], copied, result⟩
      rw [List.length_append, numTests]
      omega
    · have fits : 8 ≤ remaining := by omega
      obtain ⟨next, firstTrace, nextOutput, firstCount, moved, firstScope, firstMetadata, pcBack, firstBytes, nextWork⟩ :=
        replay_copy_work_step entry true work pc fits offsetWide
      change CopyWork initial.cpu next consumed nextOutput offset (remaining - 8) at nextWork
      obtain ⟨final, secondTrace, decoded, bound, replay, restScope, restMetadata, secondBytes, result⟩ :=
        ih (remaining - 8) (by omega) nextWork (pcBack.trans pc)
      change copyBytes produced offset 8 = .ok nextOutput at firstBytes
      have exactCopy : copyBytes produced offset remaining = .ok decoded := by
        have parts : remaining = 8 + (remaining - 8) := by omega
        rw [show copyBytes produced offset remaining = copyBytes produced offset (8 + (remaining - 8)) from
          congrArg (copyBytes produced offset) parts, copyBytes_split, firstBytes]
        exact secondBytes
      refine ⟨final, firstTrace ++ secondTrace, decoded, ?_, moved.append replay,
        scopes_append work.outside moved firstScope restScope,
      by simp [metadataTrace_append, firstMetadata, restMetadata], exactCopy, result⟩
      rw [List.length_append, firstCount]
      omega


end Snappy.UncompressBlock.X86_64
