import SnappyProofs.UncompressBlock.ARM64Replay
import SnappyReference.Block

namespace Snappy.UncompressBlock.ARM64

open Arm64

/-- Extract exactly the bytes described by the independently readable source
Span. The reference decodes elements because this local entry has no preamble. -/
def sourceBytes (initial : State) : List UInt8 :=
  (List.range (sourceSize initial)).map fun index =>
    UInt8.ofBitVec (initial.mem.read8 (sourceBase initial + BitVec.ofNat 64 index))

def reference (initial : State) : Except SnappyReference.Refusal ByteArray :=
  SnappyReference.uncompressBlock (sourceBytes initial) (outputSize initial)

/-- The parser's state at the start of an element. The destination suffix is
unconstrained and never authorizes reads. The prefix is the output of the
elements decoded so far. -/
structure LoopEntry (initial current : State) (consumed : Nat) (decodedPrefix : ByteArray) : Prop where
  atTag : current.pc = initial.pc + 20
  running : current.status = .Running
  sourceBound : consumed ≤ sourceSize initial
  outputBound : decodedPrefix.size ≤ outputSize initial
  sourceCursor : current.readReg64 (.gpr 2) = sourceBase initial + BitVec.ofNat 64 consumed
  sourceEnd : current.readReg64 (.gpr 3) = sourceBase initial + BitVec.ofNat 64 (sourceSize initial)
  outputStart : current.readReg64 (.gpr 4) = outputBase initial
  outputEnd : current.readReg64 (.gpr 5) = outputBase initial + BitVec.ofNat 64 (outputSize initial)
  outputCursor : current.readReg64 (.gpr 6) = outputBase initial + BitVec.ofNat 64 decodedPrefix.size
  outputPrefix : ∀ index (inside : index < decodedPrefix.size),
    current.mem.read8 (outputBase initial + BitVec.ofNat 64 index) = (decodedPrefix[index]'inside).toBitVec
  outside : CellsUnchangedOutsideOutput initial current

theorem prelude_initializes_loop {initial : State} (entry : CallEntry initial) :
    LoopEntry initial (evalPrelude initial) 0 ByteArray.empty := by
  have initialized := prelude_values entry
  dsimp only at initialized
  obtain ⟨pc, running, memory, source, sourceEnd, output, outputEnd, cursor⟩ := initialized
  refine ⟨pc, running, by omega, by simp, ?_, sourceEnd, output, outputEnd, ?_, ?_, ?_⟩
  · simpa using source
  · simpa using cursor
  · intro index inside
    simp at inside
  · intro address _
    rw [memory]

theorem live_call_prefix {initial : State} (entry : CallEntry initial) :
    ∃ current trace, TracedSteps initial.pc 5 trace initial current ∧
      LoopEntry initial current 0 ByteArray.empty := by
  obtain ⟨trace, executed⟩ := replay_prelude entry
  exact ⟨evalPrelude initial, trace, executed, prelude_initializes_loop entry⟩

theorem LoopEntry.source_byte {initial current : State} {consumed : Nat} {decodedPrefix : ByteArray}
    (entry : CallEntry initial) (loop : LoopEntry initial current consumed decodedPrefix)
    (offset : Nat) (valid : offset < sourceSize initial) :
    current.mem.read8 (sourceBase initial + BitVec.ofNat 64 offset) =
      initial.mem.read8 (sourceBase initial + BitVec.ofNat 64 offset) := by
  unfold Memory.read8
  rw [loop.outside]
  intro output
  exact entry.outputSeparate _ output (.inr (.inr (.inr ⟨offset, valid, rfl⟩)))

end Snappy.UncompressBlock.ARM64
