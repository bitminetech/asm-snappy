import SnappyProofs.UncompressBlock.RISCV64CopyFieldExit

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)

private theorem firstEncoding (width : CopyWidth) :
    AtEncoding (width.guard + 4) 4 (.LOAD (0, .Regidx 12, .Regidx 28, true, 1)) := by
  cases width <;> exact ⟨rfl, rfl, rfl, rfl⟩

private def second (width : CopyWidth) : CopyLane :=
  match width with
  | .two => .secondOfTwo
  | .four => .secondOfFour

def copyWideFieldSchedule (place : Placement) (consumed : Nat) (width : CopyWidth) : List Event :=
  [scheduled place.code (width.guard + 4) [⟨.read, addressAt place.source.base consumed, 1⟩]] ++
    (match width with
      | .two => copyLaneSchedule place consumed .secondOfTwo
      | .four => copyLaneSchedule place consumed .secondOfFour ++
        copyLaneSchedule place consumed .thirdOfFour ++ copyLaneSchedule place consumed .fourthOfFour) ++
    copyFieldExitSchedule place.code width

set_option maxHeartbeats 1500000 in
theorem replay_copy_wide_field {call : Invocation} {current : View} {consumed : Nat} {produced : ByteArray}
    (entry : Entry call) (p : Position call current consumed produced) (width : CopyWidth)
    (pc : current.registers.pc = addressAt call.place.code (width.guard + 4))
    (available : consumed + width.bytes ≤ call.place.source.size) :
    ∃ next trace, trace.length = (match width with | .two => 6 | .four => 11) ∧
      trace = copyWideFieldSchedule call.place consumed width ∧ ScopedPath call.place trace current.machine next.machine ∧
      Position call next (consumed + width.bytes) produced ∧ next.registers.pc = addressAt call.place.code 244 ∧
      next.registers.reg 6 = current.registers.reg 6 ∧
      next.registers.reg 28 = packInput call.place.input width.bytes consumed 0 0 := by
  have small : 2 ≤ width.bytes := by cases width <;> decide
  have oneFits : consumed < call.place.source.size := by omega
  let byte := call.place.input[consumed]'(by rw [entry.inputSize]; exact oneFits)
  let first := writeView current 4 28 (byte.toBitVec.zeroExtend 64)
  obtain ⟨load, loaded, value, pcSecond⟩ := replay_field_byte entry p pc 0 28 (by decide)
    (firstEncoding width) (by decide) (by omega)
  have firstEvent := field_event p pc 0 28 (by decide) (firstEncoding width)
  have ready : Position call first consumed produced := loaded
  have valueFirst : first.registers.reg 28 = byte.toBitVec.zeroExtend 64 := value
  have countFirst : first.registers.reg 6 = current.registers.reg 6 :=
    writeView_other current 4 28 _ 6 (by decide)
  have offSecond : width.guard + 4 + 4 = (second width).offset := by cases width <;> decide
  rw [offSecond] at pcSecond
  have secondFits : consumed + (second width).index < call.place.source.size := by
    have index : (second width).index = 1 := by cases width <;> decide
    omega
  obtain ⟨readTwo, traceTwo, lenTwo, scheduleTwo, pathTwo, twoPos, nextPC, twoCount, twoValue⟩ :=
    replay_copy_lane entry ready (second width) pcSecond secondFits
  have i0 : consumed < call.place.input.length := by rw [entry.inputSize]; exact oneFits
  have i1 : consumed + 1 < call.place.input.length := by rw [entry.inputSize]; omega
  cases width with
  | two =>
    obtain ⟨next, tail, tailSize, tailSchedule, tailPath, tailPos, tailPC, tailCount, tailValue⟩ :=
      replay_copy_field_exit entry twoPos .two nextPC available
    refine ⟨next, (_ ++ traceTwo) ++ tail, ?_, ?_, (load.append pathTwo).append tailPath,
      tailPos, tailPC, tailCount.trans (twoCount.trans countFirst), ?_⟩
    · simp [lenTwo, tailSize]
    · rw [firstEvent, scheduleTwo, tailSchedule]
      rfl
    · rw [tailValue, twoValue, valueFirst]
      change _ = packInput call.place.input 2 consumed 0 0
      simp [packInput, List.getElem?_eq_getElem i0, List.getElem?_eq_getElem i1, byte, second, CopyLane.index]
  | four =>
    have fourEnough : consumed + 4 ≤ call.place.source.size := available
    have threeFits : consumed + CopyLane.thirdOfFour.index < call.place.source.size := by
      change consumed + 2 < call.place.source.size
      omega
    have fourFits : consumed + CopyLane.fourthOfFour.index < call.place.source.size := by
      change consumed + 3 < call.place.source.size
      omega
    obtain ⟨readThree, traceThree, lenThree, scheduleThree, pathThree, threePos, thirdPC, threeCount, threeValue⟩ :=
      replay_copy_lane entry twoPos .thirdOfFour nextPC threeFits
    obtain ⟨readFour, traceFour, lenFour, scheduleFour, pathFour, fourPos, fourthPC, fourCount, fourValue⟩ :=
      replay_copy_lane entry threePos .fourthOfFour thirdPC fourFits
    obtain ⟨next, tail, tailSize, tailSchedule, tailPath, tailPos, tailPC, tailCount, tailValue⟩ :=
      replay_copy_field_exit entry fourPos .four fourthPC available
    have i2 : consumed + 1 + 1 < call.place.input.length := by rw [entry.inputSize]; omega
    have i3 : consumed + 1 + 1 + 1 < call.place.input.length := by rw [entry.inputSize]; omega
    refine ⟨next, (((_ ++ traceTwo) ++ traceThree) ++ traceFour) ++ tail, ?_, ?_,
      ((((load.append pathTwo).append pathThree).append pathFour).append tailPath), tailPos, tailPC,
      tailCount.trans (fourCount.trans (threeCount.trans (twoCount.trans countFirst))), ?_⟩
    · simp [lenTwo, lenThree, lenFour, tailSize]
    · rw [firstEvent, scheduleTwo, scheduleThree, scheduleFour, tailSchedule]
      simp only [copyWideFieldSchedule, second, Nat.add_zero, List.append_assoc]
    · rw [tailValue, fourValue, threeValue, twoValue, valueFirst]
      change _ = packInput call.place.input 4 consumed 0 0
      simp [packInput, List.getElem?_eq_getElem i0, List.getElem?_eq_getElem i1,
        List.getElem?_eq_getElem i2, List.getElem?_eq_getElem i3, byte, second, CopyLane.index]

end Snappy.UncompressBlock.RISCV64
