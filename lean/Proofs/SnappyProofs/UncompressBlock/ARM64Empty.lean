import SnappyProofs.UncompressBlock.ARM64Guards
import SnappyProofs.UncompressBlock.ARM64Return
import SnappyProofs.UncompressBlock.ARM64SilentPrimitives

namespace Snappy.UncompressBlock.ARM64

open Arm64

private theorem address_equality (base : Address) {left right : Nat}
    (leftBound : left < 2 ^ 64) (rightBound : right < 2 ^ 64) :
    (base + BitVec.ofNat 64 left == base + BitVec.ofNat 64 right) = decide (left = right) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro equal
    have natEq := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp equal)
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt leftBound, Nat.mod_eq_of_lt rightBound] using natEq
  · intro eq
    rw [eq]

/-- When there is no remaining input, exactly two guards and the selected
return run. The output remains the already initialized prefix, and the
caller receives success exactly when that prefix fills the destination. -/
theorem replay_finish_loop {initial current : State} {consumed : Nat} {decodedPrefix : ByteArray}
    (entry : CallEntry initial) (loop : LoopEntry initial current consumed decodedPrefix)
    (exhausted : consumed = sourceSize initial) :
    ∃ final trace, MetadataRun initial.pc 6 trace [] current final ∧
      final.readReg64 (.gpr 0) = (if decodedPrefix.size = outputSize initial then 0 else 2) ∧
      final.mem = current.mem ∧ final.sp = current.sp ∧ final.pc = current.readReg64 (.gpr 30) ∧
      final.status = .Running ∧ final.readReg64 (.gpr 30) = current.readReg64 (.gpr 30) ∧
      final.regs.regs 4#5 = current.regs.regs 4#5 ∧ final.regs.regs 5#5 = current.regs.regs 5#5 := by
  have loaded := loaded_outside_output entry loop.outside
  obtain ⟨inputTrace, inputGuard⟩ := replay_guard_silent Guard.inputExhausted loop.running loaded loop.atTag
  have left : current.regs.regs 2#5 = sourceBase initial + BitVec.ofNat 64 consumed := loop.sourceCursor
  have right : current.regs.regs 3#5 = sourceBase initial + BitVec.ofNat 64 (sourceSize initial) :=
    loop.sourceEnd
  have inputSame : current.regs.regs 3#5 = current.regs.regs 2#5 := by rw [left, right, exhausted]
  let atFinish := Guard.inputExhausted.after initial.pc current
  have finishPC : atFinish.pc = initial.pc + BitVec.ofNat 64 (4 * Guard.outputIncomplete.index) := by
    simp [atFinish, Guard.after, Guard.destination, Guard.taken, Guard.left, Guard.right, Guard.target,
      Guard.index, inputSame]
  have finishRunning : atFinish.status = .Running := loop.running
  have finishImage : ImageLoaded initial.pc atFinish.mem := loaded
  obtain ⟨outputTrace, outputGuard⟩ :=
    replay_guard_silent Guard.outputIncomplete finishRunning finishImage finishPC
  let selected := Guard.outputIncomplete.after initial.pc atFinish
  let ok := decide (decodedPrefix.size = outputSize initial)
  have selectedPC : selected.pc = initial.pc + BitVec.ofNat 64 (4 * returnIndex ok) := by
    have endWord : current.regs.regs 5#5 = outputBase initial + BitVec.ofNat 64 (outputSize initial) :=
      loop.outputEnd
    have producedWord : current.regs.regs 6#5 = outputBase initial + BitVec.ofNat 64 decodedPrefix.size :=
      loop.outputCursor
    have outputBound : outputSize initial < 2 ^ 64 := by have extent := entry.outputExtent; omega
    have producedBound := Nat.lt_of_le_of_lt loop.outputBound outputBound
    have same := address_equality (outputBase initial) producedBound outputBound
    by_cases full : decodedPrefix.size = outputSize initial <;>
      simp [selected, atFinish, Guard.after, Guard.afterCompare, Guard.destination, Guard.taken,
        Guard.left, Guard.right, Guard.target, Guard.index, returnIndex, ok, endWord, producedWord,
        same, full]
  have selectedRunning : selected.status = .Running := loop.running
  have selectedImage : ImageLoaded initial.pc selected.mem := loaded
  obtain ⟨returnTrace, returned⟩ := replay_return_silent ok selectedRunning selectedImage selectedPC
  let final := returnState selected ok
  refine ⟨final, _, (inputGuard.append outputGuard).append returned, ?_, rfl, rfl, ?_, loop.running, rfl, rfl, rfl⟩
  · by_cases full : decodedPrefix.size = outputSize initial <;>
      simp [final, returnState, returnStatus, ok, full, State.readReg64, RegFile.read, RegFile.write]
  · rfl

/-- The empty-source entry runs the actual prelude, both terminal guards,
and the selected return. It performs no writes and preserves the current SP. -/
theorem replay_empty {initial : State} (entry : CallEntry initial)
    (empty : sourceSize initial = 0) :
    ∃ final trace, TracedSteps initial.pc 11 trace initial final ∧
      final.readReg64 (.gpr 0) =
        (match reference initial with | .ok _ => 0 | .error _ => 2) ∧
      final.mem = initial.mem ∧ final.sp = initial.sp ∧ final.pc = initial.readReg64 (.gpr 30) ∧
      final.status = .Running := by
  obtain ⟨preludeTrace, actualPrelude⟩ := replay_prelude entry
  obtain ⟨final, ending, returned, status, mem, stack, link, live, _⟩ :=
    replay_finish_loop entry (prelude_initializes_loop entry) empty.symm
  have preludeView := prelude_values entry
  dsimp only at preludeView
  obtain ⟨_, _, unchanged, _, _, _, _, _, stackUnchanged, linkUnchanged⟩ := preludeView
  refine ⟨final, preludeTrace ++ ending, actualPrelude.append returned.traced, ?_, mem.trans unchanged,
    stack.trans stackUnchanged, link.trans linkUnchanged, live⟩
  rw [status]
  unfold reference sourceBytes
  rw [empty]
  by_cases zero : outputSize initial = 0
  · simp [zero, SnappyReference.uncompressBlock, EthLib.Networking.Snappy.decompressElements,
      Except.mapError, bind, Except.bind]
  · have nonzero : 0 ≠ outputSize initial := Ne.symm zero
    simp [nonzero, SnappyReference.uncompressBlock, EthLib.Networking.Snappy.decompressElements,
      Except.mapError, bind, Except.bind]

end Snappy.UncompressBlock.ARM64
