import SnappyProofs.FrameUncompress.RISCV64LoopInvariant

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.UncompressBlock.RISCV64 (ByteView)

structure AtAdvance (start : Invocation) (cursor : Cursor start) (used : Nat) (bytes : ByteArray) : Prop where
  registers : HeaderLoop start {cursor.cpu with pc := start.place.code + 62#64} used bytes.size
  atRow : cursor.cpu.pc = start.place.code + 422#64
  frame : FrameSaved start cursor.memory
  kept : KeptOutsideFrame start cursor.cpu
  capacity : cursor.memory.read64 start.place.output = start.memory.read64 start.place.output
  enough : 24 + start.place.length ≤ start.place.capacity
  bytesView : ByteView cursor.memory (start.place.output + 24#64) bytes

theorem resumeLoop {start : Invocation} (entry : Entry start) (before : Cursor start)
    {used size : Nat} {output : ByteArray} (ready : AtAdvance start before used output)
    (length : (before.cpu.reg 24).toNat = size)
    (fits : used + 4 + size ≤ start.place.bytes.size) :
    ∃ after : Cursor start, Path start.place.code (advanceEvents start.place) before.machine after.machine ∧
      LoopReady start after (used + 4 + size) output := by
  obtain ⟨after, trace, pc, next, keep, same⟩ := advanceChunk entry before ready.atRow
  have main := ready.registers
  have word : after.cpu.reg 22 = BitVec.ofNat 64 (used + 4 + size) := by
    rw [next, show before.cpu.reg 22 = _ from main.usedWord, regNat _ _ length, BitVec.ofNat_add, BitVec.ofNat_add]
    bv_omega
  have bound : used + 4 + size < 2^64 := by have := entry.dataEnd; omega
  have memory := same
  have preserved : KeptOutsideFrame start after.cpu := by
    apply ready.kept.update
    intro r _ _ outside
    apply keep
    intro different
    subst r
    exact outside (by decide)
  refine ⟨after, trace, ⟨⟨pc, (keep 2 (by decide)).trans main.stack, (keep 9 (by decide)).trans main.data,
    ?_, ?_, (keep 20 (by decide)).trans main.output, (keep 21 (by decide)).trans main.consumed,
    word, ?_, ?_, fits, main.outputBound⟩, memory.symm ▸ ready.frame, preserved,
    memory.symm ▸ ready.capacity, ready.enough, memory.symm ▸ ready.bytesView⟩⟩
  · rw [keep 18 (by decide)]
    exact main.size
  · rw [keep 19 (by decide)]
    exact main.wanted
  · rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  · rw [keep 23 (by decide)]
    exact main.producedValue

end Snappy.FrameUncompress.RISCV64
