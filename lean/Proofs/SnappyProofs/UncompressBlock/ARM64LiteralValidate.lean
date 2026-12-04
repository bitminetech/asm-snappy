import SnappyProofs.UncompressBlock.ARM64CopyValidate
import SnappyProofs.UncompressBlock.ARM64LiteralLoop

namespace Snappy.UncompressBlock.ARM64

open Arm64

def literalLength (state : State) : Nat := (state.regs.regs 9#5).toNat

structure LiteralValidation (initial current final : State) (consumed : Nat) (produced : ByteArray) : Prop where
  position : PayloadPosition initial final consumed produced
  sourceEnd : final.regs.regs 3#5 = sourceBase initial + BitVec.ofNat 64 (sourceSize initial)
  outputEnd : final.regs.regs 5#5 = outputBase initial + BitVec.ofNat 64 (outputSize initial)
  length : literalLength final = literalLength current
  target : final.pc = initial.pc + (if sourceSize initial < consumed + literalLength current ∨
      outputSize initial < produced.size + literalLength current then 372#64 else 136#64)

/-- Both actual literal capacity guards complete before the first payload
load or store. Either refusal reaches the corruption return. -/
theorem replay_literal_validation {initial current : State} {consumed : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (payload : PayloadPosition initial current consumed produced)
    (sourceEnd : current.regs.regs 3#5 = sourceBase initial + BitVec.ofNat 64 (sourceSize initial))
    (outputEnd : current.regs.regs 5#5 = outputBase initial + BitVec.ofNat 64 (outputSize initial))
    (pc : current.pc = initial.pc + 112#64) :
    ∃ final steps trace, MetadataRun initial.pc steps trace [] current final ∧
      steps ≤ 6 ∧ LiteralValidation initial current final consumed produced := by
  have loaded := loaded_outside_output entry payload.outside
  obtain ⟨inputTrace, inputCheck⟩ :=
    replay_length_silent LengthGuard.literalInput payload.running loaded pc
  let afterInput := LengthGuard.literalInput.after initial.pc current
  have inputPosition := guard_keeps_payload payload LengthGuard.literalInput initial.pc
  have sameSource : afterInput.regs.regs 3#5 = sourceBase initial + BitVec.ofNat 64 (sourceSize initial) := by
    unfold afterInput
    rw [LengthGuard.keeps_reg _ _ _ _ (by decide)]
    exact sourceEnd
  have sameOutput : afterInput.regs.regs 5#5 = outputBase initial + BitVec.ofNat 64 (outputSize initial) := by
    unfold afterInput
    rw [LengthGuard.keeps_reg _ _ _ _ (by decide)]
    exact outputEnd
  have sameLength : literalLength afterInput = literalLength current := by
    unfold literalLength afterInput
    rw [LengthGuard.keeps_reg _ _ _ _ (by decide)]
  have sourceFits64 : sourceSize initial < 2 ^ 64 := by have fits := entry.sourceExtent; omega
  have sourceRoom : (LengthGuard.literalInput.remaining current).toNat = sourceSize initial - consumed := by
    change (current.regs.regs 3#5 - current.regs.regs 2#5).toNat = _
    rw [sourceEnd, payload.cursors.source]
    exact span_distance _ payload.cursors.sourceWithin sourceFits64
  have tooMuchInput : LengthGuard.literalInput.refused current = true ↔
      sourceSize initial < consumed + literalLength current := by
    rw [LengthGuard.refused_iff, sourceRoom]
    change sourceSize initial - consumed < literalLength current ↔ _
    have within := payload.cursors.sourceWithin
    omega
  by_cases shortInput : sourceSize initial < consumed + literalLength current
  · have invalid := tooMuchInput.mpr shortInput
    refine ⟨afterInput, 3, inputTrace, inputCheck, by decide,
      ⟨inputPosition, sameSource, sameOutput, sameLength, ?_⟩⟩
    simp [afterInput, LengthGuard.after, invalid, shortInput]
  · have valid : LengthGuard.literalInput.refused current = false := by
      cases eq : LengthGuard.literalInput.refused current
      · rfl
      · exact False.elim (shortInput (tooMuchInput.mp eq))
    have outputPC : afterInput.pc = initial.pc + BitVec.ofNat 64 (4 * LengthGuard.literalOutput.index) := by
      simp [afterInput, LengthGuard.after, valid, LengthGuard.index]
    have outputLoaded : ImageLoaded initial.pc afterInput.mem := loaded
    obtain ⟨outputTrace, outputCheck⟩ :=
      replay_length_silent LengthGuard.literalOutput inputPosition.running outputLoaded outputPC
    let final := LengthGuard.literalOutput.after initial.pc afterInput
    have finalPosition := guard_keeps_payload inputPosition LengthGuard.literalOutput initial.pc
    have outputFits64 : outputSize initial < 2 ^ 64 := by have fits := entry.outputExtent; omega
    have outputRoom : (LengthGuard.literalOutput.remaining afterInput).toNat =
        outputSize initial - produced.size := by
      change (afterInput.regs.regs 5#5 - afterInput.regs.regs 6#5).toNat = _
      rw [sameOutput, inputPosition.cursors.output]
      exact span_distance _ payload.cursors.outputWithin outputFits64
    have tooMuchOutput : LengthGuard.literalOutput.refused afterInput = true ↔
        outputSize initial < produced.size + literalLength current := by
      rw [LengthGuard.refused_iff, outputRoom]
      change outputSize initial - produced.size < literalLength afterInput ↔ _
      rw [sameLength]
      have within := payload.cursors.outputWithin
      omega
    refine ⟨final, 6, inputTrace ++ outputTrace, inputCheck.append outputCheck, by decide,
      ⟨finalPosition, ?_, ?_, ?_, ?_⟩⟩
    · unfold final
      rw [LengthGuard.keeps_reg _ _ _ _ (by decide)]
      exact sameSource
    · unfold final
      rw [LengthGuard.keeps_reg _ _ _ _ (by decide)]
      exact sameOutput
    · unfold literalLength final
      rw [LengthGuard.keeps_reg _ _ _ _ (by decide)]
      exact sameLength
    · by_cases shortOutput : outputSize initial < produced.size + literalLength current
      · have invalid := tooMuchOutput.mpr shortOutput
        simp [final, LengthGuard.after, invalid, shortOutput]
      · have fits : LengthGuard.literalOutput.refused afterInput = false := by
          cases eq : LengthGuard.literalOutput.refused afterInput
          · rfl
          · exact False.elim (shortOutput (tooMuchOutput.mp eq))
        simp [final, LengthGuard.after, LengthGuard.index, fits, shortInput, shortOutput]

def literalSlice (initial : State) (consumed count : Nat) : ByteArray :=
  ((sourceBytes initial).drop consumed |>.take count).toByteArray

theorem literal_slice_size (initial : State) {consumed count : Nat}
    (available : consumed + count ≤ sourceSize initial) :
    (literalSlice initial consumed count).size = count := by
  simp [literalSlice, sourceBytes, List.length_take, List.length_drop,
    Nat.min_eq_left (by omega : count ≤ sourceSize initial - consumed)]

theorem literal_slice_view {initial current : State} (entry : CallEntry initial)
    (outside : CellsUnchangedOutsideOutput initial current) {consumed count : Nat}
    (available : consumed + count ≤ sourceSize initial) :
    ByteView current.mem (sourceBase initial + BitVec.ofNat 64 consumed) (literalSlice initial consumed count) := by
  intro index inside
  have width := literal_slice_size initial available
  have small : index < count := by omega
  have inSource : consumed + index < sourceSize initial := by omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, source_byte_preserved entry outside _ inSource]
  simp [literalSlice, sourceBytes, List.getElem_take, List.getElem_drop, List.getElem_map,
    List.getElem_range]

/-- Execute a validated literal through both capacity guards and the complete
data loops. Its exact result is the same slice consumed by EthLib. -/
theorem replay_literal_payload {initial current : State} {consumed : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (payload : PayloadPosition initial current consumed produced)
    (sourceEnd : current.regs.regs 3#5 = sourceBase initial + BitVec.ofNat 64 (sourceSize initial))
    (outputEnd : current.regs.regs 5#5 = outputBase initial + BitVec.ofNat 64 (outputSize initial))
    (pc : current.pc = initial.pc + 112#64)
    (inputFits : consumed + literalLength current ≤ sourceSize initial)
    (outputFits : produced.size + literalLength current ≤ outputSize initial) :
    ∃ final steps trace, MetadataRun initial.pc steps trace [] current final ∧
      steps ≤ 6 * literalLength current + 10 ∧ final.pc = initial.pc + 20 ∧
      PayloadPosition initial final (consumed + literalLength current)
        (produced ++ literalSlice initial consumed (literalLength current)) := by
  obtain ⟨start, checkedSteps, checks, execution, bound, validation⟩ :=
    replay_literal_validation entry payload sourceEnd outputEnd pc
  have startPC : start.pc = initial.pc + BitVec.ofNat 64 (4 * qwordGuardIndex true) := by
    simp [validation.target, qwordGuardIndex, Nat.not_lt.mpr inputFits, Nat.not_lt.mpr outputFits]
  let pending := literalSlice initial consumed (literalLength current)
  have size : pending.size = literalLength current := literal_slice_size initial inputFits
  have word : start.regs.regs 9#5 = BitVec.ofNat 64 pending.size := by
    rw [size, ← validation.length]
    simp [literalLength]
  have startWork : LiteralWork initial start consumed produced pending :=
    ⟨validation.position, by rwa [size], by rwa [size], word,
      literal_slice_view entry validation.position.outside inputFits⟩
  obtain ⟨final, steps, rest, replay, dataBound, tagPC, result⟩ :=
    replay_complete_wide_literal entry (literalLength current) size startWork startPC
  exact ⟨final, checkedSteps + steps, checks ++ rest, execution.append replay, by omega, tagPC,
    by simpa only [size] using result⟩

end Snappy.UncompressBlock.ARM64
