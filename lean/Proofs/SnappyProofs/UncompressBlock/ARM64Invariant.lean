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
  initializedReadable : current.mem.canRead (outputBase initial) decodedPrefix.size = true
  outputPrefix : ∀ index (inside : index < decodedPrefix.size),
    current.mem.read8 (outputBase initial + BitVec.ofNat 64 index) = (decodedPrefix[index]'inside).toBitVec
  outside : CellsUnchangedOutsideOutput initial current

theorem prelude_initializes_loop {initial : State} (entry : CallEntry initial) :
    LoopEntry initial (evalPrelude initial) 0 ByteArray.empty := by
  have initialized := prelude_values entry
  dsimp only at initialized
  obtain ⟨pc, running, memory, source, sourceEnd, output, outputEnd, cursor, _, _⟩ := initialized
  refine ⟨pc, running, by omega, by simp, ?_, sourceEnd, output, outputEnd, ?_, rfl, ?_, ?_⟩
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

theorem source_byte_preserved {initial current : State}
    (entry : CallEntry initial) (outside : CellsUnchangedOutsideOutput initial current)
    (offset : Nat) (valid : offset < sourceSize initial) :
    current.mem.read8 (sourceBase initial + BitVec.ofNat 64 offset) =
      initial.mem.read8 (sourceBase initial + BitVec.ofNat 64 offset) := by
  unfold Memory.read8
  rw [outside]
  intro output
  exact entry.outputSeparate _ output (.inr (.inr (.inr ⟨offset, valid, rfl⟩)))


theorem LoopEntry.source_byte {initial current : State} {consumed : Nat} {decodedPrefix : ByteArray}
    (entry : CallEntry initial) (loop : LoopEntry initial current consumed decodedPrefix)
    (offset : Nat) (valid : offset < sourceSize initial) :
    current.mem.read8 (sourceBase initial + BitVec.ofNat 64 offset) =
      initial.mem.read8 (sourceBase initial + BitVec.ofNat 64 offset) :=
  source_byte_preserved entry loop.outside offset valid

private theorem range_can_read_congr (left right : Memory) (address : Address) (width : Nat)
    (cells : ∀ lane < width, left.cells (address + BitVec.ofNat 64 lane) =
      right.cells (address + BitVec.ofNat 64 lane)) :
    left.canRead address width = right.canRead address width := by
  have views : (∀ accepts, left.allPerm accepts address width = right.allPerm accepts address width) ∧
      left.allNoLazyFree address width = right.allNoLazyFree address width := by
    induction width generalizing address with
    | zero => exact ⟨fun _ => rfl, rfl⟩
    | succ width ih =>
      have laneZero : left.cells address = right.cells address := by
        simpa using cells 0 (by omega)
      have next : ∀ lane < width, left.cells (address + 1#64 + BitVec.ofNat 64 lane) =
          right.cells (address + 1#64 + BitVec.ofNat 64 lane) := by
        intro lane valid
        simpa only [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64] using
          cells (lane + 1) (by omega)
      have exactTail := ih _ next
      constructor
      · intro accepts
        simp [Memory.allPerm, Memory.perm, laneZero, exactTail.1 accepts]
      · simp [Memory.allNoLazyFree, Memory.isLazyFree, laneZero, exactTail.2]
  unfold Memory.canRead
  rw [views.1 _, views.2]

private theorem subrange_readable {memory : Memory} {base : Address}
    {offset width total : Nat} (grant : memory.canRead base total = true)
    (inside : offset + width ≤ total) :
    memory.canRead (base + BitVec.ofNat 64 offset) width = true := by
  let rest := total - (offset + width)
  have shape : total = offset + (width + rest) := by dsimp [rest]; omega
  rw [shape] at grant
  have tail := (can_read_split memory base offset (width + rest) grant).2
  exact (can_read_split memory (base + BitVec.ofNat 64 offset) width rest tail).1

theorem source_range_readable {initial current : State}
    (entry : CallEntry initial) (outside : CellsUnchangedOutsideOutput initial current)
    {offset width : Nat} (inside : offset + width ≤ sourceSize initial) :
    current.mem.canRead (sourceBase initial + BitVec.ofNat 64 offset) width = true := by
  have available := subrange_readable entry.sourceReadable inside
  have same := range_can_read_congr current.mem initial.mem
    (sourceBase initial + BitVec.ofNat 64 offset) width (by
      intro lane laneInside
      apply outside
      intro output
      apply entry.outputSeparate _ output
      refine .inr (.inr (.inr ⟨offset + lane, by omega, ?_⟩))
      rw [BitVec.ofNat_add, BitVec.add_assoc])
  exact same.trans available

theorem LoopEntry.source_readable {initial current : State} {consumed : Nat} {decodedPrefix : ByteArray}
    (entry : CallEntry initial) (loop : LoopEntry initial current consumed decodedPrefix)
    {offset width : Nat} (inside : offset + width ≤ sourceSize initial) :
    current.mem.canRead (sourceBase initial + BitVec.ofNat 64 offset) width = true :=
  source_range_readable entry loop.outside inside

theorem LoopEntry.output_readable {initial current : State} {consumed : Nat} {decodedPrefix : ByteArray}
    (loop : LoopEntry initial current consumed decodedPrefix) {offset width : Nat}
    (inside : offset + width ≤ decodedPrefix.size) :
    current.mem.canRead (outputBase initial + BitVec.ofNat 64 offset) width = true :=
  subrange_readable loop.initializedReadable inside

end Snappy.UncompressBlock.ARM64
