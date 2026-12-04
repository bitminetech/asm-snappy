import SnappyProofs.UncompressBlock.RISCV64Done
import SnappyProofs.UncompressBlock.RISCV64CopyElement
import SnappyProofs.UncompressBlock.EthLibMetadata

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open Snappy.ReadLength.RISCV64 (Event)

def headerSchedule (place : Placement) (consumed produced : Nat) (head : ControlHeader) : List Event :=
  tagSchedule place consumed ++
    if head.tag.toNat % 4 = 0 then
      literalControlSchedule place (consumed + 1) produced head.tag head.field
    else copyControlSchedule place (consumed + 1) produced head.tag head.field

def endSchedule (place : Placement) (produced : Nat) : List Event :=
  [scheduled place.code 14, scheduled place.code 290] ++ statusSchedule place.code (decide (produced = place.output.size))

def scheduleSteps (place : Placement) : Nat → Nat → List ControlHeader → List Event
  | _, produced, [] => endSchedule place produced
  | consumed, produced, head :: tail =>
    headerSchedule place consumed produced head ++
      match head.next with
      | some (advance, size) => scheduleSteps place (consumed + 1 + advance) size tail
      | none => statusSchedule place.code false

def publicSchedule (p : Placement) : List Event := prologueSchedule p ++ scheduleSteps p 0 0 (publicEncoding p)

private theorem headerRestLength {call : Invocation} (entry : Entry call) (consumed : Nat) :
    (call.place.input.drop (consumed + 1)).length = call.place.source.size - (consumed + 1) := by
  simp [entry.inputSize]

theorem header_literal_schedule {call : Invocation} (entry : Entry call) {consumed produced : Nat}
    (available : consumed < call.place.source.size) (tag : UInt8) (kind : tag.toNat % 4 = 0) :
    headerSchedule call.place consumed produced
      (headerControl call.place.output.size produced tag (call.place.input.drop (consumed + 1))) =
      tagSchedule call.place consumed ++ literalElementSchedule call.place (consumed + 1) produced tag := by
  unfold headerSchedule headerControl literalElementSchedule
  simp only [kind, ite_true]
  unfold literalControlSchedule
  by_cases short : tag.toNat / 4 < 60
  · simp only [short, ite_true]
  · simp only [short, ite_false]
    have agreement : ((tag.toNat / 4 - 59) ≤ (call.place.input.drop (consumed + 1)).length) ↔
        consumed + 1 + (tag.toNat / 4 - 59) ≤ call.place.source.size := by rw [headerRestLength entry]; omega
    by_cases fits : consumed + 1 + (tag.toNat / 4 - 59) ≤ call.place.source.size
    · simp only [fits, agreement.mpr fits, ite_true]
    · simp only [fits, ite_false]

theorem header_copy_schedule {call : Invocation} (entry : Entry call) {consumed produced : Nat}
    (available : consumed < call.place.source.size) (tag : UInt8) (kind : tag.toNat % 4 ≠ 0) :
    headerSchedule call.place consumed produced
      (headerControl call.place.output.size produced tag (call.place.input.drop (consumed + 1))) =
      tagSchedule call.place consumed ++ copyElementSchedule call.place (consumed + 1) produced tag := by
  unfold headerSchedule headerControl copyElementSchedule
  simp only [kind, ite_false]
  unfold copyControlSchedule
  have agreement : ((copyWidth tag.toNat) ≤ (call.place.input.drop (consumed + 1)).length) ↔
      consumed + 1 + (copyWidth tag.toNat) ≤ call.place.source.size := by rw [headerRestLength entry]; omega
  by_cases fits : consumed + 1 + (copyWidth tag.toNat) ≤ call.place.source.size
  · simp only [fits, agreement.mpr fits, ite_true]
  · simp only [fits, ite_false]

end Snappy.UncompressBlock.RISCV64
