import SnappyProofs.UncompressBlock.ARM64LoopTransfer
import SnappyProofs.UncompressBlock.ARM64Invariant

namespace Snappy.UncompressBlock.ARM64

open Arm64

/-- Source and destination cursor positions relative to their independently
established extents. The same positions are tracked inside each element. -/
structure Cursors (initial current : State) (consumed produced : Nat) : Prop where
  source : current.regs.regs 2#5 = sourceBase initial + BitVec.ofNat 64 consumed
  output : current.regs.regs 6#5 = outputBase initial + BitVec.ofNat 64 produced
  sourceWithin : consumed ≤ sourceSize initial
  outputWithin : produced ≤ outputSize initial

theorem LoopEntry.cursors {initial current : State} {consumed : Nat} {decodedPrefix : ByteArray}
    (loop : LoopEntry initial current consumed decodedPrefix) :
    Cursors initial current consumed decodedPrefix.size :=
  ⟨loop.sourceCursor, loop.outputCursor, loop.sourceBound, loop.outputBound⟩

def Transfer.inputBytes (transfer : Transfer) : Nat :=
  if transfer.literal then transfer.size.bytes else 0

theorem Transfer.advance_registers (transfer : Transfer) (base : Address) (current : State) :
    let next := transfer.afterRepeat base (transfer.after current)
    next.regs.regs 2#5 = current.regs.regs 2#5 + BitVec.ofNat 64 transfer.inputBytes ∧
      next.regs.regs 6#5 = current.regs.regs 6#5 + BitVec.ofNat 64 transfer.size.bytes ∧
      next.regs.regs 9#5 = current.regs.regs 9#5 - BitVec.ofNat 64 transfer.size.bytes := by
  rcases transfer with ⟨literal, wide⟩
  cases literal <;> cases wide <;>
    simp [Transfer.afterRepeat, Transfer.afterDecrement, Transfer.after, Transfer.afterLoad,
      Transfer.sourceAddress, Transfer.source, Transfer.temporary, Transfer.inputBytes,
      Transfer.size, outputCursor, RegFile.write]

theorem Transfer.advance_cursors {initial current : State} {consumed produced : Nat}
    (transfer : Transfer) (cursors : Cursors initial current consumed produced)
    (sourceFits : consumed + transfer.inputBytes ≤ sourceSize initial)
    (outputFits : produced + transfer.size.bytes ≤ outputSize initial) :
    Cursors initial (transfer.afterRepeat initial.pc (transfer.after current))
      (consumed + transfer.inputBytes) (produced + transfer.size.bytes) := by
  obtain ⟨source, output, _⟩ := transfer.advance_registers initial.pc current
  refine ⟨?_, ?_, sourceFits, outputFits⟩
  · rw [source, cursors.source, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [output, cursors.output, BitVec.ofNat_add, BitVec.add_assoc]

def remainingBytes (initial : State) (consumed produced : Nat) : Nat :=
  (sourceSize initial - consumed) + (outputSize initial - produced)

/-- Each actual transfer and loop back edge uses positive byte credit.
Only literals consume source bytes, whereas both paths advance output. -/
theorem Transfer.byte_credit_decreases {initial current : State} {consumed produced : Nat}
    (transfer : Transfer) (cursors : Cursors initial current consumed produced)
    (sourceFits : consumed + transfer.inputBytes ≤ sourceSize initial)
    (outputFits : produced + transfer.size.bytes ≤ outputSize initial) :
    remainingBytes initial (consumed + transfer.inputBytes) (produced + transfer.size.bytes) <
      remainingBytes initial consumed produced := by
  have positive : 0 < transfer.size.bytes := by
    rcases transfer with ⟨literal, wide⟩
    cases wide
    · change 0 < 1
      decide
    · change 0 < 8
      decide
  have source := cursors.sourceWithin
  have output := cursors.outputWithin
  unfold remainingBytes
  omega

end Snappy.UncompressBlock.ARM64
