import SnappyProofs.UncompressBlock.ARM64ElementStart
import SnappyProofs.UncompressBlock.ARM64LiteralLength
import SnappyProofs.UncompressBlock.ARM64LongSetup
import SnappyProofs.UncompressBlock.ARM64Corrupt
import SnappyProofs.UncompressBlock.ARM64SilentPrimitives

namespace Snappy.UncompressBlock.ARM64

open Arm64

def LiteralResult (initial final : State) (consumed : Nat) (produced : ByteArray) (length : Nat) : Prop :=
  if consumed + length ≤ sourceSize initial ∧ produced.size + length ≤ outputSize initial then
    LoopEntry initial final (consumed + length) (produced ++ literalSlice initial consumed length) ∧
      PermissionsUnchanged initial final
  else
    CorruptResult initial final

/-- A decoded literal either appends the exact source slice and resumes the
outer loop, or takes the corruption return without touching its payload. -/
theorem replay_literal_body {initial current : State} {consumed : Nat} {produced : ByteArray}
    {length : Nat} (entry : CallEntry initial)
    (position : PayloadPosition initial current consumed produced)
    (pc : current.pc = initial.pc + 112#64) (decodedLength : literalLength current = length) :
    ∃ final steps trace, MetadataRun initial.pc steps trace [] current final ∧
      steps ≤ 6 * length + 10 ∧ LiteralResult initial final consumed produced length := by
  by_cases fits : consumed + length ≤ sourceSize initial ∧ produced.size + length ≤ outputSize initial
  · obtain ⟨final, steps, trace, ran, bound, atTag, payload⟩ :=
      replay_literal_payload entry position position.sourceEnd position.outputEnd pc
        (by simpa only [decodedLength] using fits.1) (by simpa only [decodedLength] using fits.2)
    rw [decodedLength] at bound payload
    refine ⟨final, steps, trace, ran, bound, ?_⟩
    simpa only [LiteralResult, ite_eq_left fits] using
      And.intro (payload.toLoopEntry atTag) payload.permissions
  · have insufficient : sourceSize initial < consumed + length ∨
        outputSize initial < produced.size + length := by omega
    obtain ⟨beforeReturn, steps, checkedTrace, checked, bound, result⟩ :=
      replay_literal_validation entry position position.sourceEnd position.outputEnd pc
    have atReturn : beforeReturn.pc = initial.pc + BitVec.ofNat 64 (4 * returnIndex false) := by
      have target := result.target
      rw [decodedLength, ite_eq_left insufficient] at target
      exact target
    obtain ⟨returnTrace, returned⟩ := replay_return_silent false result.position.running
      (loaded_outside_output entry result.position.outside) atReturn
    refine ⟨returnState beforeReturn false, steps + 2, checkedTrace ++ returnTrace,
      checked.append returned, by omega, ?_⟩
    rw [LiteralResult, ite_eq_right fits]
    exact ⟨rfl, rfl, result.position.outside, result.position.permissions, result.position.running⟩

/-- Follow the real short literal header, length checks, and payload or
corruption return from the literal tag dispatch. -/
theorem replay_short_literal_element {initial current : State} {consumed : Nat}
    {produced : ByteArray} {tag : BitVec 8} (entry : CallEntry initial)
    (position : PayloadPosition initial current consumed produced)
    (pc : current.pc = initial.pc + 40#64)
    (tagWord : current.regs.regs 7#5 = tag.zeroExtend 64)
    (short : tag.toNat / 4 < 60) :
    let length := tag.toNat / 4 + 1
    ∃ final steps trace, MetadataRun initial.pc steps trace [] current final ∧
      steps ≤ 6 * length + 15 ∧ LiteralResult initial final consumed produced length := by
  obtain ⟨body, headerTrace, header, bodyPosition, bodyPC, length⟩ :=
    replay_short_header entry position pc tagWord short
  have header := header.silent bodyPosition.running (by decide : 10 < 95) pc (by decide)
  obtain ⟨final, steps, bodyTrace, ran, bound, result⟩ :=
    replay_literal_body entry bodyPosition bodyPC length
  exact ⟨final, 5 + steps, headerTrace ++ bodyTrace, header.append ran, by omega, result⟩

def longHeaderWords (initial : State) (consumed width : Nat) : List Address :=
  if consumed + width ≤ sourceSize initial then
    (metadataSlice initial consumed width).map fun byte => byte.toBitVec.zeroExtend 64
  else []

def LongLiteralResult (initial final : State) (consumed : Nat) (produced : ByteArray)
    (width : Nat) : Prop :=
  if consumed + width ≤ sourceSize initial then
    let field := metadataSlice initial consumed width
    LiteralResult initial final (consumed + width) produced
      (EthLib.Base.ByteOrder.ofLE field.toArray.toVector + 1)
  else
    CorruptResult initial final

/-- Follow the long literal header through either metadata refusal or the
live little-endian parser and literal capacity/transfer checks. -/
theorem replay_long_literal_element {initial current : State} {consumed : Nat}
    {produced : ByteArray} {tag : BitVec 8} (entry : CallEntry initial)
    (position : PayloadPosition initial current consumed produced)
    (pc : current.pc = initial.pc + 40#64)
    (tagWord : current.regs.regs 7#5 = tag.zeroExtend 64)
    (long : 60 ≤ tag.toNat / 4) :
    let width := tag.toNat / 4 - 59
    ∃ final steps trace, MetadataRun initial.pc steps trace (longHeaderWords initial consumed width) current final ∧
      steps ≤ 6 * (outputSize initial - produced.size) + 44 ∧
      LongLiteralResult initial final consumed produced width := by
  obtain ⟨header, headerTrace, headerRan, headerPosition, headerPC, upperEq⟩ :=
    replay_long_header entry position pc tagWord long
  have headerRan := headerRan.silent headerPosition.running (by decide : 10 < 95) pc (by decide)
  have low : 60 ≤ (header.regs.regs 9#5).toNat := upperEq.symm ▸ long
  have high : (header.regs.regs 9#5).toNat ≤ 63 := by rw [upperEq]; have := tag.isLt; omega
  let width := tag.toNat / 4 - 59
  have widthEq : literalFieldWidth header = width := by simp only [literalFieldWidth, upperEq, width]
  have widthBound : width ≤ 4 := by dsimp [width]; omega
  by_cases fits : consumed + width ≤ sourceSize initial
  · have fitsField : consumed + literalFieldWidth header ≤ sourceSize initial := by simpa only [widthEq] using fits
    obtain ⟨body, parsedTrace, parsed, bodyPC, source, decodedLength, memory, running, stable⟩ :=
      replay_long_literal_length entry headerPosition headerPosition.sourceEnd headerPC low high fitsField
    have feed : (metadataSlice initial consumed (literalFieldWidth header)).map (fun byte => byte.toBitVec.zeroExtend 64) =
        longHeaderWords initial consumed width := by simp only [widthEq, longHeaderWords, ite_eq_left fits]
    rw [feed] at parsed
    let field := metadataSlice initial consumed width
    have size : field.length = width := by
      simp [field, metadataSlice, sourceBytes]
      omega
    rw [widthEq, show metadataSlice initial consumed width = field from rfl, size] at source
    have bodyPosition : PayloadPosition initial body (consumed + width) produced :=
      headerPosition.readonlyAdvance fits source memory running stable
    let length := EthLib.Base.ByteOrder.ofLE field.toArray.toVector + 1
    have lengthEq : literalLength body = length :=
      decodedLength.trans (congrArg
        (fun w => EthLib.Base.ByteOrder.ofLE (metadataSlice initial consumed w).toArray.toVector + 1)
        widthEq)
    let parseSteps := 7 + 6 * (metadataSlice initial consumed (literalFieldWidth header)).length
    have parseBound : parseSteps ≤ 31 := by
      unfold parseSteps
      rw [widthEq, show metadataSlice initial consumed width = field from rfl, size]
      omega
    by_cases bodyFits : consumed + width + length ≤ sourceSize initial ∧
        produced.size + length ≤ outputSize initial
    · obtain ⟨final, bodySteps, bodyTrace, ran, bound, result⟩ :=
        replay_literal_body entry bodyPosition bodyPC lengthEq
      refine ⟨final, 3 + parseSteps + bodySteps, (headerTrace ++ parsedTrace) ++ bodyTrace, ?_, by omega, ?_⟩
      · simpa only [List.nil_append, List.append_nil] using (headerRan.append parsed).append ran
      · change LongLiteralResult initial final consumed produced width
        rw [LongLiteralResult, ite_eq_left fits]
        exact result
    · have insufficient : sourceSize initial < consumed + width + length ∨
          outputSize initial < produced.size + length := by omega
      obtain ⟨beforeReturn, checkedSteps, checkedTrace, checked, bound, result⟩ :=
        replay_literal_validation entry bodyPosition bodyPosition.sourceEnd bodyPosition.outputEnd bodyPC
      have atReturn : beforeReturn.pc = initial.pc + BitVec.ofNat 64 (4 * returnIndex false) := by
        have target := result.target
        rw [lengthEq, ite_eq_left insufficient] at target
        exact target
      obtain ⟨returnTrace, returned⟩ := replay_return_silent false result.position.running
        (loaded_outside_output entry result.position.outside) atReturn
      refine ⟨returnState beforeReturn false, 3 + parseSteps + checkedSteps + 2,
        ((headerTrace ++ parsedTrace) ++ checkedTrace) ++ returnTrace, ?_, by omega, ?_⟩
      · simpa only [List.nil_append, List.append_nil] using ((headerRan.append parsed).append checked).append returned
      · rw [LongLiteralResult, ite_eq_left fits]
        change LiteralResult initial (returnState beforeReturn false) (consumed + width) produced length
        rw [LiteralResult, ite_eq_right bodyFits]
        exact ⟨rfl, rfl, result.position.outside, result.position.permissions, result.position.running⟩
  · have insufficient : sourceSize initial < consumed + literalFieldWidth header := by rw [widthEq]; omega
    obtain ⟨guardTrace, guard, target⟩ :=
      replay_long_width_guard entry headerPosition headerPosition.sourceEnd headerPC low high
    rw [ite_eq_left insufficient] at target
    let beforeReturn := afterLongWidthGuard initial.pc header
    have live : beforeReturn.status = .Running := headerPosition.running
    have guard := guard.silent live (by decide : 15 < 95) headerPC (by decide)
    have loaded : ImageLoaded initial.pc beforeReturn.mem := loaded_outside_output entry headerPosition.outside
    obtain ⟨returnTrace, returned⟩ := replay_return_silent false live loaded target
    refine ⟨returnState beforeReturn false, 9, (headerTrace ++ guardTrace) ++ returnTrace, ?_, by omega, ?_⟩
    · change MetadataRun initial.pc 9 _ (longHeaderWords initial consumed width) current _
      rw [longHeaderWords, ite_eq_right fits]
      exact (headerRan.append guard).append returned
    · rw [LongLiteralResult, ite_eq_right fits]
      exact ⟨rfl, rfl, headerPosition.outside, headerPosition.permissions, headerPosition.running⟩

end Snappy.UncompressBlock.ARM64
