import SnappyProofs.UncompressBlock.X86_64LiteralElement
import SnappyProofs.UncompressBlock.EthLibMetadata

namespace Snappy.UncompressBlock.X86_64

open X86

def AtRefusal (initial current : Cpu) : Prop :=
  current.rip = initial.rip + 379#64 ∧ current.ms = none ∧ CellsUnchangedOutsideOutput initial current ∧
    current.regs.rsp = initial.regs.rsp

def ElementOutcome (initial current : Cpu) (consumed : Nat) (result : Option (Nat × ByteArray)) : Prop :=
  match result with
  | some (count, produced) => LoopEntry initial current (consumed + count) produced
  | none => AtRefusal initial current

private theorem relative_literal_agreement {initial : CallState} {final : Cpu} {consumed fieldWidth count : Nat}
    {produced : ByteArray}
    (result : if consumed + fieldWidth + count ≤ sourceSize initial.cpu ∧
        produced.size + count ≤ outputSize initial.cpu then
      LoopEntry initial.cpu final (consumed + fieldWidth + count)
        (produced ++ literalSlice initial.cpu (consumed + fieldWidth) count)
      else AtRefusal initial.cpu final) (fits : consumed + fieldWidth ≤ sourceSize initial.cpu) :
    ElementOutcome initial.cpu final consumed
      (relativeLiteral (outputSize initial.cpu) produced
        ((sourceBytes initial.cpu).drop (consumed + fieldWidth)) fieldWidth count) := by
  have sourceSizeDrop : ((sourceBytes initial.cpu).drop (consumed + fieldWidth)).length =
      sourceSize initial.cpu - (consumed + fieldWidth) := by simp [sourceBytes, List.length_drop]
  have countFits : (count ≤ sourceSize initial.cpu - (consumed + fieldWidth) ∧ produced.size + count ≤ outputSize initial.cpu) ↔
      (consumed + fieldWidth + count ≤ sourceSize initial.cpu ∧ produced.size + count ≤ outputSize initial.cpu) := by omega
  unfold relativeLiteral
  rw [sourceSizeDrop]
  by_cases valid : consumed + fieldWidth + count ≤ sourceSize initial.cpu ∧ produced.size + count ≤ outputSize initial.cpu
  · rw [ite_eq_left (countFits.mpr valid)]
    rw [ite_eq_left valid] at result
    change LoopEntry initial.cpu final (consumed + (fieldWidth + count))
      (produced ++ literalSlice initial.cpu (consumed + fieldWidth) count)
    rw [← Nat.add_assoc]
    exact result
  · rw [ite_eq_right (fun h => valid (countFits.mp h))]
    rw [ite_eq_right valid] at result
    exact result

def elementBytes (result : Option (Nat × ByteArray)) : Nat :=
  (result.map Prod.fst).getD 0

private theorem relative_literal_bound {initial : CallState} {consumed fieldWidth count bound : Nat}
    {produced : ByteArray} (fits : consumed + fieldWidth ≤ sourceSize initial.cpu) :
    (if consumed + fieldWidth + count ≤ sourceSize initial.cpu ∧
        produced.size + count ≤ outputSize initial.cpu then 8 * count + bound else bound) ≤
      8 * elementBytes (relativeLiteral (outputSize initial.cpu) produced
        ((sourceBytes initial.cpu).drop (consumed + fieldWidth)) fieldWidth count) + bound := by
  have sourceSizeDrop : ((sourceBytes initial.cpu).drop (consumed + fieldWidth)).length =
      sourceSize initial.cpu - (consumed + fieldWidth) := by simp [sourceBytes, List.length_drop]
  have iff : (count ≤ sourceSize initial.cpu - (consumed + fieldWidth) ∧ produced.size + count ≤ outputSize initial.cpu) ↔
      (consumed + fieldWidth + count ≤ sourceSize initial.cpu ∧ produced.size + count ≤ outputSize initial.cpu) := by omega
  unfold relativeLiteral
  rw [sourceSizeDrop]
  by_cases valid : consumed + fieldWidth + count ≤ sourceSize initial.cpu ∧
      produced.size + count ≤ outputSize initial.cpu
  · rw [ite_eq_left valid, ite_eq_left (iff.mpr valid)]
    simp only [elementBytes, Option.map_some, Option.getD_some]
    omega
  · rw [ite_eq_right valid, ite_eq_right (fun h => valid (iff.mp h))]
    simp [elementBytes]

theorem replay_literal_element {initial : CallState} {current : Cpu} {consumed : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (position : Position initial.cpu current consumed produced)
    (tag : UInt8) (isLiteral : tag.toNat % 4 = 0)
    (atLiteral : current.rip = initial.cpu.rip + 46#64)
    (value : current.regs.rax = tag.toBitVec.zeroExtend 64) :
    ∃ final trace, trace.length ≤ 8 * elementBytes
        (relativeElement (outputSize initial.cpu) tag ((sourceBytes initial.cpu).drop consumed) produced) + 52 ∧
      Traced initial.cpu.rip trace current final ∧ ScopedReads initial.cpu (writesSince initial.cpu current) trace ∧
      metadataTrace initial.cpu trace =
        (observeHeader (outputSize initial.cpu) produced.size tag ((sourceBytes initial.cpu).drop consumed)).fields ∧
      ElementOutcome initial.cpu final consumed
        (relativeElement (outputSize initial.cpu) tag ((sourceBytes initial.cpu).drop consumed) produced) := by
  obtain ⟨header, first, firstLen, decoded, headerFree, pc, regs, mem, live⟩ :=
    replay_literal_dispatch entry (position.image entry) position.running atLiteral value
  have headerPosition := position.after_rax regs mem live
  have tagNat : tag.toBitVec.toNat = tag.toNat := rfl
  rw [tagNat] at pc regs
  have headerValue : header.regs.rax = BitVec.ofNat 64 (tag.toNat / 4) := by rw [regs]; rfl
  have tagLimit : tag.toNat / 4 < 64 := by have := tag.toBitVec.isLt; omega
  by_cases short : tag.toNat / 4 < 60
  · have shortPC : header.rip = initial.cpu.rip + 54#64 := by simpa [short] using pc
    obtain ⟨final, trace, bound, replay, payloadScope, payloadMetadata, outcome⟩ := replay_short_literal_body entry headerPosition shortPC headerValue short
    have relative := relative_literal_agreement (fieldWidth := 0) (count := tag.toNat / 4 + 1) (initial := initial)
      (consumed := consumed) (produced := produced) (by simpa only [Nat.add_zero, AtRefusal] using outcome)
      (by simpa using position.sourceWithin)
    refine ⟨final, first ++ trace, ?_, decoded.append replay, scopes_append position.outside decoded (headerFree.scopedReads _) payloadScope, ?_, ?_⟩
    · have estimate := relative_literal_bound (initial := initial) (produced := produced) (consumed := consumed)
        (fieldWidth := 0) (count := tag.toNat / 4 + 1) (bound := 15) (by simpa using position.sourceWithin)
      simp only [Nat.add_zero] at estimate
      simp only [List.length_append, firstLen, relativeElement, isLiteral, short, ite_eq_left]
      omega
    · simp [metadataTrace_append, headerFree.metadata_none, payloadMetadata, observeHeader, isLiteral, short]
    · simpa only [relativeElement, isLiteral, ite_true, short, ite_eq_left, Nat.add_zero] using relative
  · have widePC : header.rip = initial.cpu.rip + 60#64 := by simpa [short] using pc
    obtain ⟨final, trace, bound, replay, payloadScope, payloadMetadata, outcome⟩ :=
      replay_long_literal_body entry headerPosition widePC headerValue (by omega) tagLimit
    let width := tag.toNat / 4 - 59
    let length := fieldValue ((sourceBytes initial.cpu).drop consumed) width + 1
    change (if consumed + width + length ≤ sourceSize initial.cpu ∧ produced.size + length ≤ outputSize initial.cpu then
      LoopEntry initial.cpu final (consumed + width + length)
        (produced ++ literalSlice initial.cpu (consumed + width) length)
    else AtRefusal initial.cpu final) at outcome
    have lengthInput : ((sourceBytes initial.cpu).drop consumed).length = sourceSize initial.cpu - consumed := by
      simp [sourceBytes, List.length_drop]
    have within := position.sourceWithin
    have bytesResult : relativeElement (outputSize initial.cpu) tag ((sourceBytes initial.cpu).drop consumed) produced =
        (if width ≤ ((sourceBytes initial.cpu).drop consumed).length then
          relativeLiteral (outputSize initial.cpu) produced ((sourceBytes initial.cpu).drop (consumed + width)) width length
        else none) := by
      simp only [relativeElement, isLiteral, ite_true, short, ite_false]
      rw [List.drop_drop]
    change trace.length ≤ (if consumed + width + length ≤ sourceSize initial.cpu ∧
        produced.size + length ≤ outputSize initial.cpu then 8 * length + 49 else 49) at bound
    refine ⟨final, first ++ trace, ?_, decoded.append replay, scopes_append position.outside decoded (headerFree.scopedReads _) payloadScope, ?_, ?_⟩
    · rw [List.length_append, firstLen, bytesResult]
      by_cases available : consumed + width ≤ sourceSize initial.cpu
      · have sizes : width ≤ ((sourceBytes initial.cpu).drop consumed).length := by rw [lengthInput]; omega
        rw [ite_eq_left sizes]
        have estimate := relative_literal_bound (initial := initial) (produced := produced)
          (consumed := consumed) (fieldWidth := width) (count := length) (bound := 49) available
        omega
      · have sizes : ¬ width ≤ ((sourceBytes initial.cpu).drop consumed).length := by rw [lengthInput]; omega
        have denied : ¬ (consumed + width + length ≤ sourceSize initial.cpu ∧
            produced.size + length ≤ outputSize initial.cpu) := by omega
        rw [ite_eq_right sizes]
        rw [ite_eq_right denied] at bound
        simp only [elementBytes, Option.map_none, Option.getD_none, Nat.mul_zero, Nat.zero_add]
        omega
    · have fits : width ≤ ((sourceBytes initial.cpu).drop consumed).length ↔
          consumed + width ≤ sourceSize initial.cpu := by rw [lengthInput]; omega
      simp only [metadataTrace_append, headerFree.metadata_none, payloadMetadata, List.nil_append,
        observeHeader, isLiteral, short, ite_true, ite_false]
      change (if consumed + width ≤ sourceSize initial.cpu then _ else []) =
        HeaderObservation.fields (if width ≤ ((sourceBytes initial.cpu).drop consumed).length then _ else _)
      by_cases valid : consumed + width ≤ sourceSize initial.cpu
      · rw [ite_eq_left valid, ite_eq_left (fits.mpr valid)]
      · rw [ite_eq_right valid, ite_eq_right (fun good => valid (fits.mp good))]
    · rw [bytesResult]
      by_cases available : consumed + width ≤ sourceSize initial.cpu
      · have sizes : width ≤ ((sourceBytes initial.cpu).drop consumed).length := by rw [lengthInput]; omega
        rw [ite_eq_left sizes]
        exact relative_literal_agreement (initial := initial) outcome available
      · have sizes : ¬ width ≤ ((sourceBytes initial.cpu).drop consumed).length := by rw [lengthInput]; omega
        rw [ite_eq_right sizes]
        change AtRefusal initial.cpu final
        have denied : ¬ (consumed + width + length ≤ sourceSize initial.cpu ∧
            produced.size + length ≤ outputSize initial.cpu) := by omega
        exact (by simpa only [denied, ite_false] using outcome)

end Snappy.UncompressBlock.X86_64
