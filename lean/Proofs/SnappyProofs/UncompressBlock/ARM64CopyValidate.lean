import SnappyProofs.UncompressBlock.ARM64SilentPrimitives
import SnappyProofs.UncompressBlock.ARM64CopyStart
import SnappyProofs.UncompressBlock.ARM64LengthGuard

namespace Snappy.UncompressBlock.ARM64

open Arm64

private def offsetZeroBranch : Instr := .cbz .W64 false (.gpr 10) 100

private theorem offset_zero_decode : decoded 68 = some offsetZeroBranch := by
  decide +kernel

def copyOffset (state : State) : Nat := (state.regs.regs 10#5).toNat
def copyLength (state : State) : Nat := (state.regs.regs 9#5).toNat

private def afterOffsetZero (base : Address) (state : State) : State :=
  { state with pc := base + (if state.regs.regs 10#5 = 0#64 then 372#64 else 276#64) }

private theorem offset_zero_effect (base : Address) (state : State) (pc : state.pc = base + 272#64) :
    (program base).evalInst offsetZeroBranch state = afterOffsetZero base state := by
  by_cases zero : state.regs.regs 10#5 = 0#64 <;>
    simp [Program.evalInst, execInstWithSvc, offsetZeroBranch, afterOffsetZero, State.readReg,
      State.readReg64, RegFile.read, State.setPC, State.advancePC, pc, zero, BitVec.add_assoc]

theorem span_distance (base : Address) {before after : Nat}
    (ordered : before ≤ after) (noWrap : after < 2 ^ 64) :
    ((base + BitVec.ofNat 64 after) - (base + BitVec.ofNat 64 before)).toNat = after - before := by
  have fits : before < 2 ^ 64 := by omega
  have cancel : (base + BitVec.ofNat 64 after) - (base + BitVec.ofNat 64 before) =
      BitVec.ofNat 64 after - BitVec.ofNat 64 before := by bv_omega
  rw [cancel, BitVec.ofNat_sub_ofNat_of_le _ _ fits ordered,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

structure CopyValidation (initial current final : State) (consumed : Nat) (produced : ByteArray) : Prop where
  state : PayloadPosition initial final consumed produced
  outputStart : final.regs.regs 4#5 = outputBase initial
  outputEnd : final.regs.regs 5#5 = outputBase initial + BitVec.ofNat 64 (outputSize initial)
  offset : copyOffset final = copyOffset current
  length : copyLength final = copyLength current
  target : final.pc = initial.pc + (if copyOffset current = 0 ∨ produced.size < copyOffset current ∨
      outputSize initial < produced.size + copyLength current then 372#64 else 300#64)

theorem guard_keeps_payload {initial current : State} {consumed : Nat} {produced : ByteArray}
    (position : PayloadPosition initial current consumed produced) (guard : LengthGuard) (base : Address) :
    PayloadPosition initial (guard.after base current) consumed produced := by
  refine ⟨⟨?_, ?_, position.cursors.sourceWithin, position.cursors.outputWithin⟩,
    position.output, position.initialized, position.permissions, position.outside, position.running, ?_, ?_, ?_⟩
  · rw [guard.keeps_reg _ _ _ (by decide)]
    exact position.cursors.source
  · rw [guard.keeps_reg _ _ _ (by decide)]
    exact position.cursors.output
  · rw [guard.keeps_reg _ _ _ (by decide)]
    exact position.sourceEnd
  · rw [guard.keeps_reg _ _ _ (by decide)]
    exact position.outputStart
  · rw [guard.keeps_reg _ _ _ (by decide)]
    exact position.outputEnd

/-- The actual validation rejects zero or out-of-prefix copy offsets and
over-capacity lengths before entering a memory-writing loop. -/
theorem replay_copy_validation {initial current : State} {consumed : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (payload : PayloadPosition initial current consumed produced)
    (outputStart : current.regs.regs 4#5 = outputBase initial)
    (outputEnd : current.regs.regs 5#5 = outputBase initial + BitVec.ofNat 64 (outputSize initial))
    (pc : current.pc = initial.pc + 272#64) :
    ∃ final trace steps, MetadataRun initial.pc steps trace [] current final ∧
      steps ≤ 7 ∧ CopyValidation initial current final consumed produced := by
  have loaded := loaded_outside_output entry payload.outside
  have zeroCheck := MetadataRun.singleSilent (by decide : 68 < 95) offset_zero_decode payload.running loaded pc (by decide)
  rw [offset_zero_effect initial.pc current pc] at zeroCheck
  let nonzero := afterOffsetZero initial.pc current
  have position : PayloadPosition initial nonzero consumed produced := payload.relocate rfl rfl rfl
  by_cases zero : current.regs.regs 10#5 = 0#64
  · have isZero : copyOffset current = 0 := by simp [copyOffset, zero]
    refine ⟨nonzero, _, 1, zeroCheck, by decide, ⟨position, outputStart, outputEnd, rfl, rfl, ?_⟩⟩
    simp [nonzero, afterOffsetZero, zero, isZero]
  · have isNonzero : copyOffset current ≠ 0 := by
      intro empty
      apply zero
      exact BitVec.eq_of_toNat_eq empty
    have offsetPC : nonzero.pc = initial.pc + BitVec.ofNat 64 (4 * LengthGuard.copyOffset.index) := by
      simp [nonzero, afterOffsetZero, zero, LengthGuard.index]
    obtain ⟨offsetTrace, offsetGuard⟩ :=
      replay_length_silent LengthGuard.copyOffset position.running loaded offsetPC
    let inside := LengthGuard.copyOffset.after initial.pc nonzero
    have offsetPosition := guard_keeps_payload position LengthGuard.copyOffset initial.pc
    have insideStart : inside.regs.regs 4#5 = outputBase initial := by
      change (LengthGuard.copyOffset.after initial.pc nonzero).regs.regs 4#5 = _
      rw [LengthGuard.keeps_reg _ _ _ _ (by decide)]
      exact outputStart
    have insideEnd : inside.regs.regs 5#5 = outputBase initial + BitVec.ofNat 64 (outputSize initial) := by
      change (LengthGuard.copyOffset.after initial.pc nonzero).regs.regs 5#5 = _
      rw [LengthGuard.keeps_reg _ _ _ _ (by decide)]
      exact outputEnd
    have insideOffset : copyOffset inside = copyOffset current := by
      unfold copyOffset inside
      rw [LengthGuard.keeps_reg _ _ _ _ (by decide)]
      rfl
    have insideLength : copyLength inside = copyLength current := by
      unfold copyLength inside
      rw [LengthGuard.keeps_reg _ _ _ _ (by decide)]
      rfl
    have outputFits64 : outputSize initial < 2 ^ 64 := by have bound := entry.outputExtent; omega
    have used : (LengthGuard.copyOffset.remaining nonzero).toNat = produced.size := by
      change (current.regs.regs 6#5 - current.regs.regs 4#5).toNat = produced.size
      rw [payload.cursors.output, outputStart]
      have prefixFits : produced.size < 2 ^ 64 :=
        Nat.lt_of_le_of_lt payload.cursors.outputWithin outputFits64
      simpa using span_distance (outputBase initial) (before := 0) (after := produced.size)
        (by omega) prefixFits
    have rejects : LengthGuard.copyOffset.refused nonzero = true ↔ produced.size < copyOffset current := by
      rw [LengthGuard.refused_iff, used]
      rfl
    by_cases tooFar : produced.size < copyOffset current
    · have invalid := rejects.mpr tooFar
      refine ⟨inside, _, 1 + 3, zeroCheck.append offsetGuard, by decide,
        ⟨offsetPosition, insideStart, insideEnd, insideOffset, insideLength, ?_⟩⟩
      simp [inside, LengthGuard.after, invalid, tooFar]
    · have valid : LengthGuard.copyOffset.refused nonzero = false := by
        cases equal : LengthGuard.copyOffset.refused nonzero
        · rfl
        · exact False.elim (tooFar (rejects.mp equal))
      have sizePC : inside.pc = initial.pc + BitVec.ofNat 64 (4 * LengthGuard.copyOutput.index) := by
        simp [inside, LengthGuard.after, valid, LengthGuard.index]
      have insideLoaded : ImageLoaded initial.pc inside.mem := loaded
      obtain ⟨lengthTrace, lengthGuard⟩ :=
        replay_length_silent LengthGuard.copyOutput offsetPosition.running insideLoaded sizePC
      let final := LengthGuard.copyOutput.after initial.pc inside
      have finalPosition := guard_keeps_payload offsetPosition LengthGuard.copyOutput initial.pc
      have room : (LengthGuard.copyOutput.remaining inside).toNat = outputSize initial - produced.size := by
        change (inside.regs.regs 5#5 - inside.regs.regs 6#5).toNat = _
        rw [insideEnd, offsetPosition.cursors.output]
        exact span_distance _ payload.cursors.outputWithin outputFits64
      have rejects : LengthGuard.copyOutput.refused inside = true ↔
          outputSize initial < produced.size + copyLength current := by
        rw [LengthGuard.refused_iff, room]
        change outputSize initial - produced.size < copyLength inside ↔ _
        rw [insideLength]
        have available := payload.cursors.outputWithin
        omega
      refine ⟨final, _, (1 + 3) + 3, (zeroCheck.append offsetGuard).append lengthGuard, by decide,
        ⟨finalPosition, ?_, ?_, ?_, ?_, ?_⟩⟩
      · change (LengthGuard.copyOutput.after initial.pc inside).regs.regs 4#5 = _
        rw [LengthGuard.keeps_reg _ _ _ _ (by decide)]
        exact insideStart
      · change (LengthGuard.copyOutput.after initial.pc inside).regs.regs 5#5 = _
        rw [LengthGuard.keeps_reg _ _ _ _ (by decide)]
        exact insideEnd
      · unfold copyOffset final
        rw [LengthGuard.keeps_reg _ _ _ _ (by decide)]
        exact insideOffset
      · unfold copyLength final
        rw [LengthGuard.keeps_reg _ _ _ _ (by decide)]
        exact insideLength
      · by_cases tooLong : outputSize initial < produced.size + copyLength current
        · have invalid := rejects.mpr tooLong
          simp [final, LengthGuard.after, invalid, tooLong]
        · have fits : LengthGuard.copyOutput.refused inside = false := by
            cases equal : LengthGuard.copyOutput.refused inside
            · rfl
            · exact False.elim (tooLong (rejects.mp equal))
          simp [final, LengthGuard.after, LengthGuard.index, fits, isNonzero, tooFar, tooLong]

end Snappy.UncompressBlock.ARM64
