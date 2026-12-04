import SnappyProofs.UncompressBlock.RISCV64FieldReference

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)

def ElementExit (call : Invocation) (next : View) (consumed : Nat)
    (result : Option (Nat × ByteArray)) : Prop :=
  match result with
  | some (width, out) => LoopEntry call next (consumed + width) out
  | none => AtRefusal call next

def literalControlSchedule (place : Placement) (consumed produced : Nat) (tag : UInt8) (field : Nat) : List Event :=
  [scheduled place.code 32, scheduled place.code 36, scheduled place.code 40] ++
    if tag.toNat / 4 < 60 then
      [scheduled place.code 44, scheduled place.code 46] ++
        literalSchedule place consumed produced (tag.toNat / 4 + 1)
    else
      let width := tag.toNat / 4 - 59
      wideLengthSchedule place consumed width ++
        if consumed + width ≤ place.source.size then
          literalSchedule place (consumed + width) produced
            (field + 1)
        else []

def literalElementSchedule (place : Placement) (consumed produced : Nat) (tag : UInt8) : List Event :=
  literalControlSchedule place consumed produced tag
    (fieldValue (place.input.drop consumed) (tag.toNat / 4 - 59))

theorem replay_literal_element {call : Invocation} {current : View} {consumed : Nat}
    {produced : ByteArray} (entry : Entry call) (p : Position call current consumed produced)
    (pc : current.registers.pc = addressAt call.place.code 32) (tag : UInt8)
    (tagWord : current.registers.reg 17 = tag.toBitVec.zeroExtend 64) (literal : tag.toNat % 4 = 0) :
    ∃ next trace, trace = literalElementSchedule call.place consumed produced.size tag ∧ ScopedPath call.place trace current.machine next.machine ∧
      ElementExit call next consumed (relativeElement call.place.output.size tag
        (call.place.input.drop consumed) produced) ∧
      trace.length ≤ 7 * call.place.source.size + 37 := by
  obtain ⟨decoded, head, headSize, headSchedule, replay, atDecoded, select, value⟩ :=
    replay_literal_dispatch entry p pc tag tagWord
  have tagByte := tag.toBitVec.isLt
  change tag.toNat < 256 at tagByte
  have inputLen : (call.place.input.drop consumed).length = call.place.source.size - consumed := by
    simp [entry.inputSize]
  by_cases short : tag.toNat / 4 < 60
  · rw [ite_eq_left short] at select
    obtain ⟨sized, lengthTrace, lengthSize, lengthSchedule, lengthPath, atSized, bodyPC, count⟩ :=
      replay_short_literal_length entry atDecoded select value
    have fitsWord : tag.toNat / 4 + 1 < 2 ^ 64 := by omega
    obtain ⟨next, body, bodySize, bodySchedule, path, exit⟩ := replay_literal_body entry atSized bodyPC count fitsWord
    have bound := atSized.inputBound
    refine ⟨next, (head ++ lengthTrace) ++ body, ?_, (replay.append lengthPath).append path, ?_, ?_⟩
    · rw [literalElementSchedule, literalControlSchedule, ite_eq_left short, headSchedule, lengthSchedule, bodySchedule, List.append_assoc]
    · unfold relativeElement
      rw [ite_eq_left literal, ite_eq_left short]
      unfold relativeLiteral
      have agree : (tag.toNat / 4 + 1 ≤ (call.place.input.drop consumed).length ∧
          produced.size + (tag.toNat / 4 + 1) ≤ call.place.output.size) ↔
          (consumed + (tag.toNat / 4 + 1) ≤ call.place.source.size ∧
            produced.size + (tag.toNat / 4 + 1) ≤ call.place.output.size) := by rw [inputLen]; omega
      by_cases yes : consumed + (tag.toNat / 4 + 1) ≤ call.place.source.size ∧
          produced.size + (tag.toNat / 4 + 1) ≤ call.place.output.size
      · rw [ite_eq_left (agree.mpr yes)]
        rw [ite_eq_left yes] at exit
        simpa only [ElementExit, Nat.zero_add, literalBytes] using exit
      · rw [ite_eq_right (fun ok => yes (agree.mp ok))]
        rwa [ite_eq_right yes] at exit
    · rw [List.length_append, List.length_append, headSize, lengthSize]
      split at bodySize <;> omega
  · rw [ite_eq_right short] at select
    have upper : tag.toNat / 4 < 64 := by omega
    obtain ⟨sized, lengthTrace, lengthSchedule, lengthPath, outcome⟩ :=
      replay_wide_length entry atDecoded select value (Nat.le_of_not_gt short) upper
    let width := tag.toNat / 4 - 59
    have widthBound : width ≤ 4 := by dsimp [width]; omega
    have fieldGuard : (width ≤ (call.place.input.drop consumed).length) ↔
        (consumed + width ≤ call.place.source.size) := by
      rw [inputLen]
      have := p.inputBound
      omega
    by_cases fieldFits : consumed + width ≤ call.place.source.size
    · rw [ite_eq_left fieldFits] at outcome
      obtain ⟨lengthSize, atSized, pc88, count⟩ := outcome
      have sourceFits : consumed + width ≤ call.place.input.length := by rwa [entry.inputSize]
      have packed := field_of_input call.place.input width consumed widthBound sourceFits
      have packedFits := packInput_fits call.place.input width consumed widthBound sourceFits
      let length := fieldValue (call.place.input.drop consumed) width + 1
      have fitsWord : length < 2 ^ 64 := by dsimp [length]; omega
      have registerCount : sized.registers.reg 6 = BitVec.ofNat 64 length := by
        rw [count, show length = (packInput call.place.input width consumed 0 0).toNat + 1 by rw [packed],
          BitVec.ofNat_add, BitVec.ofNat_toNat]
        rfl
      obtain ⟨next, body, bodySize, bodySchedule, path, exit⟩ := replay_literal_body entry atSized pc88 registerCount fitsWord
      have inLength : ((call.place.input.drop consumed).drop width).length =
          call.place.source.size - (consumed + width) := by simp [List.drop_drop, entry.inputSize]
      have agree : (length ≤ ((call.place.input.drop consumed).drop width).length ∧
          produced.size + length ≤ call.place.output.size) ↔
          (consumed + width + length ≤ call.place.source.size ∧
            produced.size + length ≤ call.place.output.size) := by rw [inLength]; omega
      refine ⟨next, (head ++ lengthTrace) ++ body, ?_, (replay.append lengthPath).append path, ?_, ?_⟩
      · rw [literalElementSchedule, literalControlSchedule, ite_eq_right short]
        dsimp only
        rw [ite_eq_left fieldFits, headSchedule, lengthSchedule, bodySchedule, List.append_assoc]
      · unfold relativeElement
        rw [ite_eq_left literal, ite_eq_right short]
        dsimp only
        rw [ite_eq_left (fieldGuard.mpr fieldFits)]
        unfold relativeLiteral
        change ElementExit _ _ _ (if length ≤ ((call.place.input.drop consumed).drop width).length ∧
          produced.size + length ≤ call.place.output.size then _ else _)
        by_cases yes : consumed + width + length ≤ call.place.source.size ∧
            produced.size + length ≤ call.place.output.size
        · rw [ite_eq_left (agree.mpr yes)]
          rw [ite_eq_left yes] at exit
          simpa only [ElementExit, literalBytes, List.drop_drop, Nat.add_assoc] using exit
        · rw [ite_eq_right (fun ok => yes (agree.mp ok))]
          rw [ite_eq_right yes] at exit
          exact exit
      · rw [List.length_append, List.length_append, headSize, lengthSize]
        split at bodySize <;> omega
    · rw [ite_eq_right fieldFits] at outcome
      refine ⟨sized, head ++ lengthTrace, ?_, replay.append lengthPath, ?_, ?_⟩
      · rw [literalElementSchedule, literalControlSchedule, ite_eq_right short]
        dsimp only
        rw [ite_eq_right fieldFits, headSchedule, lengthSchedule, List.append_nil]
      · unfold relativeElement
        rw [ite_eq_left literal, ite_eq_right short]
        dsimp only
        rw [ite_eq_right (fun yes => fieldFits (fieldGuard.mp yes))]
        exact outcome.2
      · rw [List.length_append, headSize, outcome.1]
        omega

end Snappy.UncompressBlock.RISCV64
