import SnappyProofs.UncompressBlock.RISCV64CopyOneCheck
import SnappyProofs.UncompressBlock.RISCV64CopyOneField
import SnappyProofs.UncompressBlock.RISCV64CopyWideField

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)

def AtCopyBody (call : Invocation) (view : View) (consumed : Nat) (produced : ByteArray)
    (length offset : Nat) : Prop :=
  Position call view consumed produced ∧ view.registers.pc = addressAt call.place.code 244 ∧
    view.registers.reg 6 = BitVec.ofNat 64 length ∧ view.registers.reg 28 = BitVec.ofNat 64 offset

def AfterCopyHeader (call : Invocation) (view : View) (consumed : Nat)
    (produced : ByteArray) (tag : UInt8) : Prop :=
  let width := copyWidth tag.toNat
  if consumed + width ≤ call.place.source.size then
    AtCopyBody call view (consumed + width) produced (copyTagLen tag.toNat)
      (copyTagHigh tag.toNat + fieldValue (call.place.input.drop consumed) width)
  else AtRefusal call view

def copyOneHeaderSchedule (place : Placement) (consumed : Nat) : List Event :=
  [scheduled place.code 132] ++
    if consumed < place.source.size then copyOneFieldSchedule place consumed else []

def copyWideHeaderSchedule (place : Placement) (consumed : Nat) (width : CopyWidth) : List Event :=
  [scheduled place.code width.guard] ++
    if consumed + width.bytes ≤ place.source.size then copyWideFieldSchedule place consumed width else []

def copyHeaderSchedule (place : Placement) (consumed : Nat) (tag : UInt8) : List Event :=
  [scheduled place.code 126, scheduled place.code 128] ++
    if tag.toNat % 4 = 1 then copyOneHeaderSchedule place consumed
    else copyWideDispatchSchedule place.code ++
      if tag.toNat % 4 = 2 then copyWideHeaderSchedule place consumed .two
      else [scheduled place.code 202] ++ copyWideHeaderSchedule place consumed .four

private theorem fieldOne (entry : Entry call) {consumed : Nat}
    (available : consumed < call.place.source.size) :
    fieldValue (call.place.input.drop consumed) 1 =
      (call.place.input[consumed]'(by rw [entry.inputSize]; exact available)).toNat := by
  have fits : consumed + 1 ≤ call.place.input.length := by rw [entry.inputSize]; omega
  rw [← field_of_input call.place.input 1 consumed (by decide) fits]
  simp [packInput, List.getElem?_eq_getElem (show consumed < call.place.input.length by omega), BitVec.zeroExtend]

private theorem replay_copy_one_header {call : Invocation} {current : View} {consumed : Nat} {produced : ByteArray}
    (entry : Entry call) (p : Position call current consumed produced)
    (pc : current.registers.pc = addressAt call.place.code 132) (tag : UInt8)
    (tagWord : current.registers.reg 17 = tag.toBitVec.zeroExtend 64) (kind : tag.toNat % 4 = 1) :
    ∃ next trace, trace.length ≤ 10 ∧ trace = copyOneHeaderSchedule call.place consumed ∧ ScopedPath call.place trace current.machine next.machine ∧
      AfterCopyHeader call next consumed produced tag := by
  obtain ⟨opened, pre, preSize, preSchedule, prePath, prePos, preTag, ok⟩ := replay_copy_one_check entry p pc
  have width : copyWidth tag.toNat = 1 := by simp [copyWidth, kind]
  by_cases available : consumed < call.place.source.size
  · rw [ite_eq_left available] at ok
    obtain ⟨next, field, fieldSize, fieldSchedule, fieldPath, position, pc244, count, offset⟩ :=
      replay_copy_one_field entry prePos ok tag (preTag.trans tagWord) kind available
    refine ⟨next, pre ++ field, ?_, ?_, prePath.append fieldPath, ?_⟩
    · rw [List.length_append, preSize, fieldSize]
      decide
    · rw [copyOneHeaderSchedule, ite_eq_left available, preSchedule, fieldSchedule]
    · unfold AfterCopyHeader
      rw [width, ite_eq_left (show consumed + 1 ≤ call.place.source.size by omega)]
      rw [fieldOne entry available]
      exact ⟨position, pc244, count, offset⟩
  · rw [ite_eq_right available] at ok
    refine ⟨opened, pre, by rw [preSize]; decide, ?_, prePath, ?_⟩
    · rw [copyOneHeaderSchedule, ite_eq_right available, List.append_nil, preSchedule]
    unfold AfterCopyHeader
    rw [width, ite_eq_right (show ¬consumed + 1 ≤ call.place.source.size by omega)]
    exact ok

private theorem replay_copy_wide_header_tail {call : Invocation} {current : View} {consumed : Nat}
    {produced : ByteArray} (entry : Entry call) (p : Position call current consumed produced)
    (width : CopyWidth) (pc : current.registers.pc = addressAt call.place.code width.guard)
    (tag : UInt8) (notOne : tag.toNat % 4 ≠ 1) (widthEq : copyWidth tag.toNat = width.bytes)
    (requested : current.registers.reg 7 = BitVec.ofNat 64 width.bytes)
    (remaining : current.registers.reg 29 = BitVec.ofNat 64 (call.place.source.size - consumed))
    (count : current.registers.reg 6 = BitVec.ofNat 64 (copyTagLen tag.toNat)) :
    ∃ next trace, trace.length ≤ 12 ∧ trace = copyWideHeaderSchedule call.place consumed width ∧ ScopedPath call.place trace current.machine next.machine ∧
      AfterCopyHeader call next consumed produced tag := by
  obtain ⟨checked, check, checkSize, checkSchedule, checkPath, checkedPos, checkedCount, outcome⟩ :=
    replay_copy_wide_check entry p width pc requested remaining
  have bound : width.bytes ≤ 4 := by cases width <;> decide
  by_cases available : consumed + width.bytes ≤ call.place.source.size
  · rw [ite_eq_left available] at outcome
    obtain ⟨next, field, fieldSize, fieldSchedule, fieldPath, finalPos, pc244, finalCount, finalValue⟩ :=
      replay_copy_wide_field entry checkedPos width outcome available
    have numeric := field_of_input call.place.input width.bytes consumed bound (by rwa [entry.inputSize])
    have word : packInput call.place.input width.bytes consumed 0 0 =
        BitVec.ofNat 64 (fieldValue (call.place.input.drop consumed) width.bytes) := by
      simp [← numeric, BitVec.ofNat_toNat]
    refine ⟨next, check ++ field, ?_, ?_, checkPath.append fieldPath, ?_⟩
    · rw [List.length_append, checkSize, fieldSize]
      cases width <;> simp
    · rw [copyWideHeaderSchedule, ite_eq_left available, fieldSchedule, checkSchedule]
    · unfold AfterCopyHeader
      rw [widthEq, ite_eq_left available, copyTagHigh, ite_eq_right notOne, Nat.zero_add]
      exact ⟨finalPos, pc244, finalCount.trans (checkedCount.trans count), finalValue.trans word⟩
  · rw [ite_eq_right available] at outcome
    refine ⟨checked, check, by rw [checkSize]; decide, ?_, checkPath, ?_⟩
    · rw [copyWideHeaderSchedule, ite_eq_right available, List.append_nil, checkSchedule]
    unfold AfterCopyHeader
    rw [widthEq, ite_eq_right available]
    exact outcome

theorem replay_copy_header {call : Invocation} {current : View} {consumed : Nat} {produced : ByteArray}
    (entry : Entry call) (p : Position call current consumed produced)
    (pc : current.registers.pc = addressAt call.place.code 126) (tag : UInt8)
    (tagWord : current.registers.reg 17 = tag.toBitVec.zeroExtend 64)
    (kindWord : current.registers.reg 5 = BitVec.ofNat 64 (tag.toNat % 4)) :
    ∃ next trace, trace.length ≤ 20 ∧ trace = copyHeaderSchedule call.place consumed tag ∧ ScopedPath call.place trace current.machine next.machine ∧
      AfterCopyHeader call next consumed produced tag := by
  obtain ⟨chosen, head, headSize, headSchedule, headPath, atChosen, select, keepKind, keepTag⟩ :=
    replay_copy_dispatch entry p pc kindWord (by omega)
  by_cases one : tag.toNat % 4 = 1
  · rw [ite_eq_left one] at select
    obtain ⟨next, body, bodySize, bodySchedule, bodyPath, result⟩ :=
      replay_copy_one_header entry atChosen select tag (keepTag.trans tagWord) one
    exact ⟨next, head ++ body, by rw [List.length_append, headSize]; omega,
      by rw [copyHeaderSchedule, ite_eq_left one, headSchedule, bodySchedule], headPath.append bodyPath, result⟩
  · rw [ite_eq_right one] at select
    obtain ⟨wide, wideTrace, wideSize, wideSchedule, widePath, widePosition, widePC, lengthWord, remaining, requested⟩ :=
      replay_copy_wide_dispatch entry atChosen select tag (keepTag.trans tagWord) (keepKind.trans kindWord) one
    by_cases two : tag.toNat % 4 = 2
    · rw [ite_eq_left two] at widePC
      have width : copyWidth tag.toNat = CopyWidth.two.bytes := by simp [copyWidth, two, CopyWidth.bytes]
      obtain ⟨next, body, bodySize, bodySchedule, bodyPath, result⟩ :=
        replay_copy_wide_header_tail entry widePosition .two widePC tag one width requested remaining lengthWord
      exact ⟨next, (head ++ wideTrace) ++ body, by rw [List.length_append, List.length_append, headSize, wideSize]; omega,
        by rw [copyHeaderSchedule, ite_eq_right one, ite_eq_left two, headSchedule, wideSchedule, bodySchedule, List.append_assoc],
        (headPath.append widePath).append bodyPath, result⟩
    · rw [ite_eq_right two] at widePC
      obtain ⟨marker, atMarker, markerPC, request, count, stillRemaining⟩ :=
        replay_copy_wide_marker entry widePosition widePC
      have width : copyWidth tag.toNat = CopyWidth.four.bytes := by simp [copyWidth, one, two, CopyWidth.bytes]
      obtain ⟨next, body, bodySize, bodySchedule, bodyPath, result⟩ :=
        replay_copy_wide_header_tail entry atMarker .four markerPC tag one width request (stillRemaining.trans remaining)
          (count.trans lengthWord)
      refine ⟨next, ((head ++ wideTrace) ++ _) ++ body, ?_, ?_,
        ((headPath.append widePath).append marker).append bodyPath, result⟩
      · simp only [List.length_append, headSize, wideSize, List.length_cons, List.length_nil]
        omega
      · rw [copyHeaderSchedule, ite_eq_right one, ite_eq_right two, headSchedule, wideSchedule, bodySchedule,
          scheduled_at (data := []) widePC rfl]
        simp only [List.append_assoc]

end Snappy.UncompressBlock.RISCV64
