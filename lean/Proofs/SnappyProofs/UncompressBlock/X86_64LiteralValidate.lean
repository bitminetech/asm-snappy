import SnappyProofs.UncompressBlock.X86_64Position
import SnappyProofs.UncompressBlock.X86_64LiteralPayload
import SnappyProofs.UncompressBlock.X86_64Bounds

namespace Snappy.UncompressBlock.X86_64

open X86

def literalLength (state : Cpu) : Nat := state.regs.rdi.toNat

theorem replay_literal_validation {initial : CallState} {current : Cpu} {consumed : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (position : Position initial.cpu current consumed produced)
    (pc : current.rip = initial.cpu.rip + 106#64) :
    ∃ final trace, trace.length ≤ 8 ∧ Traced initial.cpu.rip trace current final ∧ ReadFree trace ∧
      Position initial.cpu final consumed produced ∧ final.regs.rdi = current.regs.rdi ∧
      final.rip = initial.cpu.rip +
        (if sourceSize initial.cpu < consumed + literalLength current ∨
            outputSize initial.cpu < produced.size + literalLength current then 379#64 else 136#64) := by
  have sourceWithin := position.sourceWithin
  have outputWithin := position.outputWithin
  have sourceRoom : (LimitCheck.literalInput.available current).toNat = sourceSize initial.cpu - consumed := by
    change (current.regs.r8 - current.regs.rdx).toNat = _
    rw [position.sourceEnd, position.sourceCursor]
    exact span_distance _ sourceWithin (by have := entry.sourceEnd; omega)
  obtain ⟨input, inputTrace, inputLen, inputRun, inputFree, inputPC, inputRegs, inputMem, inputLive⟩ :=
    replay_limit .literalInput entry (position.image entry) position.running pc
  have fromInput : Position initial.cpu input consumed produced := position.after_rax inputRegs inputMem inputLive
  have inputLength : input.regs.rdi = current.regs.rdi := by rw [inputRegs]; rfl
  have inputAmount : (LimitCheck.literalInput.amount current).toNat = literalLength current := rfl
  rw [sourceRoom, inputAmount] at inputPC
  by_cases inputShort : sourceSize initial.cpu < consumed + literalLength current
  · have exceeds : sourceSize initial.cpu - consumed < literalLength current := by omega
    exact ⟨input, inputTrace, by omega, inputRun, inputFree, fromInput, inputLength,
      by simpa [inputShort, exceeds] using inputPC⟩
  · have fits : ¬ sourceSize initial.cpu - consumed < literalLength current := by omega
    rw [ite_eq_right fits] at inputPC
    have outputRoom : (LimitCheck.literalOutput.available input).toNat = outputSize initial.cpu - produced.size := by
      change (input.regs.r10 - input.regs.r11).toNat = _
      rw [fromInput.outputEnd, fromInput.outputCursor]
      exact span_distance _ outputWithin (by have := entry.outputEnd; omega)
    obtain ⟨final, outputTrace, outputLen, outputRun, outputFree, finalPC, finalRegs, finalMem, finalLive⟩ :=
      replay_limit .literalOutput entry (fromInput.image entry) inputLive inputPC
    have finalPosition := fromInput.after_rax finalRegs finalMem finalLive
    have finalLength : final.regs.rdi = current.regs.rdi := by rw [finalRegs]; exact inputLength
    have outputAmount : (LimitCheck.literalOutput.amount input).toNat = literalLength current := by
      change input.regs.rdi.toNat = _
      rw [inputLength]
      rfl
    rw [outputRoom, outputAmount] at finalPC
    refine ⟨final, inputTrace ++ outputTrace, by simp [inputLen, outputLen], inputRun.append outputRun,
      inputFree.append outputFree, finalPosition, finalLength, ?_⟩
    by_cases outputShort : outputSize initial.cpu < produced.size + literalLength current
    · have exceeds : outputSize initial.cpu - produced.size < literalLength current := by omega
      simpa [outputShort, exceeds] using finalPC
    · have enough : ¬ outputSize initial.cpu - produced.size < literalLength current := by omega
      change final.rip = initial.cpu.rip + (if _ then 379#64 else 136#64) at finalPC
      simpa [inputShort, outputShort, enough] using finalPC

def literalSlice (initial : Cpu) (consumed count : Nat) : ByteArray :=
  ((sourceBytes initial).drop consumed |>.take count).toByteArray

theorem literal_slice_size (initial : Cpu) {consumed count : Nat}
    (available : consumed + count ≤ sourceSize initial) :
    (literalSlice initial consumed count).size = count := by
  simp [literalSlice, sourceBytes, List.length_take, List.length_drop,
    Nat.min_eq_left (by omega : count ≤ sourceSize initial - consumed)]

theorem literal_slice_view {initial : CallState} {current : Cpu}
    (entry : CallEntry initial) (outside : CellsUnchangedOutsideOutput initial.cpu current)
    {consumed count : Nat} (available : consumed + count ≤ sourceSize initial.cpu) :
    ByteView current.mem (sourceBase initial.cpu + BitVec.ofNat 64 consumed) (literalSlice initial.cpu consumed count) := by
  intro index inside
  have width := literal_slice_size initial.cpu available
  have small : index < count := by omega
  have inSource : consumed + index < sourceSize initial.cpu := by omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [outside.read_eq _ (fun write => entry.outputSeparate _ write (.inr (.inr (.inr (.inl ⟨_, inSource, rfl⟩)))))]
  simp [literalSlice, sourceBytes, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]

theorem replay_literal_payload {initial : CallState} {current : Cpu} {consumed : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (position : Position initial.cpu current consumed produced)
    (pc : current.rip = initial.cpu.rip + 106#64)
    (inputFits : consumed + literalLength current ≤ sourceSize initial.cpu)
    (outputFits : produced.size + literalLength current ≤ outputSize initial.cpu) :
    ∃ final trace, trace.length ≤ 8 * literalLength current + 13 ∧ Traced initial.cpu.rip trace current final ∧
      ScopedReads initial.cpu (writesSince initial.cpu current) trace ∧ metadataTrace initial.cpu trace = [] ∧
      LoopEntry initial.cpu final (consumed + literalLength current)
        (produced ++ literalSlice initial.cpu consumed (literalLength current)) := by
  obtain ⟨checked, validation, bound, ran, checksFree, parsed, amount, startPC⟩ :=
    replay_literal_validation entry position pc
  have dataPC : checked.rip = initial.cpu.rip + 136#64 := by
    simpa [Nat.not_lt.mpr inputFits, Nat.not_lt.mpr outputFits] using startPC
  let pending := literalSlice initial.cpu consumed (literalLength current)
  have size : pending.size = literalLength current := literal_slice_size initial.cpu inputFits
  have count : checked.regs.rdi = BitVec.ofNat 64 pending.size := by
    rw [size, amount]
    rw [literalLength, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have start : LiteralWork initial.cpu checked consumed produced pending :=
    ⟨parsed.running, by rwa [size], by rwa [size], parsed.sourceCursor, parsed.outputCursor,
      parsed.sourceEnd, parsed.outputStart, parsed.outputEnd, count, parsed.outputPrefix,
      literal_slice_view entry parsed.outside inputFits, parsed.outside, parsed.stack, parsed.initialized⟩
  obtain ⟨final, dataTrace, dataBound, replay, dataScope, dataMetadata, result⟩ :=
    replay_wide_literal entry (literalLength current) size start dataPC
  exact ⟨final, validation ++ dataTrace, by rw [List.length_append]; omega,
    ran.append replay,
    scopes_append position.outside ran (checksFree.scopedReads _) dataScope, by simp [metadataTrace_append, checksFree.metadata_none, dataMetadata], by simpa only [size] using result⟩

end Snappy.UncompressBlock.X86_64
