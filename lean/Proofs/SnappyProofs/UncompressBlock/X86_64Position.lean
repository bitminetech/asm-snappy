import SnappyProofs.UncompressBlock.X86_64Memory
import SnappyProofs.UncompressBlock.X86_64Tag

namespace Snappy.UncompressBlock.X86_64

open X86

/-- The two borrowed span cursors and output prefix, independently of which
instruction will next consume or validate an element. -/
abbrev Position (initial current : Cpu) (consumed : Nat) (produced : ByteArray) : Prop :=
  LoopEntry initial { current with rip := initial.rip + 23 } consumed produced

theorem position_of_loop {initial current : Cpu} {consumed : Nat} {produced : ByteArray}
    (loop : LoopEntry initial current consumed produced) : Position initial current consumed produced :=
  ⟨rfl, loop.running, loop.sourceWithin, loop.outputWithin, loop.sourceCursor, loop.sourceEnd,
   loop.outputStart, loop.outputEnd, loop.outputCursor, loop.outputPrefix, loop.outside, loop.stack, loop.initialized⟩

theorem Position.image {initial : CallState} {current : Cpu} {consumed : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (position : Position initial.cpu current consumed produced) :
    ImageLoaded initial.cpu.rip current.mem :=
  image_kept entry.code position.outside
    (fun address writable fetched => entry.outputSeparate address writable (.inl fetched))

theorem Position.relocate {initial current final : Cpu} {consumed : Nat} {produced : ByteArray}
    (position : Position initial current consumed produced)
    (memory : final.mem = current.mem) (running : final.ms = none)
    (source : final.regs.rdx = current.regs.rdx) (sourceEnd : final.regs.r8 = current.regs.r8)
    (outputStart : final.regs.r9 = current.regs.r9) (outputEnd : final.regs.r10 = current.regs.r10)
    (outputCursor : final.regs.r11 = current.regs.r11)
    (stack : final.regs.rsp = current.regs.rsp) : Position initial final consumed produced := by
  refine ⟨rfl, running, position.sourceWithin, position.outputWithin,
    source.trans position.sourceCursor, sourceEnd.trans position.sourceEnd,
    outputStart.trans position.outputStart, outputEnd.trans position.outputEnd,
    outputCursor.trans position.outputCursor, ?_, ?_, stack.trans position.stack, position.initialized.relocate memory⟩
  · intro index inside
    change final.mem.read _ = _
    rw [memory]
    exact position.outputPrefix index inside
  · exact position.outside.relocate memory

theorem Position.after_rax {initial current final : Cpu} {consumed : Nat} {produced : ByteArray} {value : Val}
    (position : Position initial current consumed produced)
    (registers : final.regs = current.regs.set .rax value)
    (memory : final.mem = current.mem) (running : final.ms = none) :
    Position initial final consumed produced := by
  apply position.relocate memory running <;> rw [registers] <;> rfl

theorem Position.after_rdi {initial current final : Cpu} {consumed : Nat} {produced : ByteArray} {value : Val}
    (position : Position initial current consumed produced)
    (registers : final.regs = current.regs.set .rdi value)
    (memory : final.mem = current.mem) (running : final.ms = none) :
    Position initial final consumed produced := by
  apply position.relocate memory running <;> rw [registers] <;> rfl

theorem Position.after_rsi {initial current final : Cpu} {consumed : Nat} {produced : ByteArray} {value : Val}
    (position : Position initial current consumed produced)
    (registers : final.regs = current.regs.set .rsi value)
    (memory : final.mem = current.mem) (running : final.ms = none) :
    Position initial final consumed produced := by
  apply position.relocate memory running <;> rw [registers] <;> rfl

theorem Position.after_tag {initial : CallState} {current : Cpu} {consumed : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (loop : LoopEntry initial.cpu current consumed produced)
    (remaining : consumed < sourceSize initial.cpu) :
    ∃ final trace, trace.length = 6 ∧ Traced initial.cpu.rip trace current final ∧
      (∀ prior, ScopedReads initial.cpu prior trace) ∧
      metadataTrace initial.cpu trace =
        [(initial.cpu.mem.read (sourceBase initial.cpu + BitVec.ofNat 64 consumed)).toNat] ∧
      let tag := initial.cpu.mem.read (sourceBase initial.cpu + BitVec.ofNat 64 consumed)
      final.rip = initial.cpu.rip + (if tag.toNat % 4 = 0 then 46#64 else 189#64) ∧
      final.regs.rax = tag.zeroExtend 64 ∧ Position initial.cpu final (consumed + 1) produced := by
  have loaded := (position_of_loop loop).image entry
  obtain ⟨final, trace, n, ran, scope, metadata, pc, tag, source, sourceEnd, outputStart, outputEnd,
    output, stack, memory, live⟩ := replay_next_tag entry loop loaded remaining
  refine ⟨final, trace, n, ran, scope, metadata, pc, tag, ⟨rfl, live, by omega, loop.outputWithin, source,
    sourceEnd.trans loop.sourceEnd, outputStart.trans loop.outputStart, outputEnd.trans loop.outputEnd,
    output.trans loop.outputCursor, ?_, ?_, stack.trans loop.stack, loop.initialized.relocate memory⟩⟩
  · intro index inside
    change final.mem.read _ = _
    rw [memory]
    exact loop.outputPrefix index inside
  · exact loop.outside.relocate memory

end Snappy.UncompressBlock.X86_64
