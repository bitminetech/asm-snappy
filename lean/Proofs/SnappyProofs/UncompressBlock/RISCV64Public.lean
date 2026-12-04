import SnappyProofs.UncompressBlock.RISCV64Expected
import SnappyProofs.UncompressBlock.RISCV64PublicSchedule

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open Snappy.ReadLength.RISCV64 (Event)

def eraseInput (p : Placement) : Placement := { p with input := [] }

theorem SamePlacement.erased {a b : Placement} (same : SamePlacement a b) : eraseInput a = eraseInput b := by
  cases a
  cases b
  rcases same with ⟨rfl, rfl, rfl, rfl, rfl⟩
  rfl

private theorem wide_loop_erased (p : Placement) (count consumed : Nat) :
    wideLoopSchedule (eraseInput p) count consumed = wideLoopSchedule p count consumed := by
  induction count generalizing consumed with
  | zero => rfl
  | succ count ih =>
    simp only [wideLoopSchedule, ih]
    rfl

private theorem literal_control_erased (p : Placement) (consumed produced : Nat) (tag : UInt8) (field : Nat) :
    literalControlSchedule (eraseInput p) consumed produced tag field =
      literalControlSchedule p consumed produced tag field := by
  unfold literalControlSchedule
  split
  · rfl
  · dsimp only [wideLengthSchedule]
    by_cases h : consumed + (tag.toNat / 4 - 59) ≤ p.source.size
    · rw [ite_eq_left h]
      have erased : consumed + (tag.toNat / 4 - 59) ≤ (eraseInput p).source.size := h
      rw [ite_eq_left erased]
      rw [wide_loop_erased]
      rfl
    · have erased : ¬consumed + (tag.toNat / 4 - 59) ≤ (eraseInput p).source.size := h
      rw [ite_eq_right h, ite_eq_right erased]
      rfl

private theorem header_schedule_erased (p : Placement) (consumed produced : Nat) (head : ControlHeader) :
    headerSchedule (eraseInput p) consumed produced head = headerSchedule p consumed produced head := by
  unfold headerSchedule
  split
  · rw [literal_control_erased]
    rfl
  · rfl

private theorem schedule_steps_erased (p : Placement) (consumed produced : Nat) (tape : List ControlHeader) :
    scheduleSteps (eraseInput p) consumed produced tape = scheduleSteps p consumed produced tape := by
  induction tape generalizing consumed produced with
  | nil => rfl
  | cons head tail ih =>
    simp only [scheduleSteps, header_schedule_erased]
    cases head.next with
    | none => rfl
    | some data =>
      obtain ⟨advance, size⟩ := data
      exact congrArg (headerSchedule p consumed produced head ++ ·) (ih (consumed + 1 + advance) size)

theorem public_schedule_eq {a b : Invocation} (same : PublicEq a b) :
    publicSchedule a.place = publicSchedule b.place := by
  obtain ⟨places, _, encoding⟩ := same
  have base : prologueSchedule a.place = prologueSchedule b.place := by
    change prologueSchedule (eraseInput a.place) = prologueSchedule (eraseInput b.place)
    rw [places.erased]
  rw [publicSchedule, publicSchedule, base, encoding, ← schedule_steps_erased a.place,
    ← schedule_steps_erased b.place, places.erased]

theorem ProtectedEq.public {a b : Invocation} (same : ProtectedEq a b) : PublicEq a b := by
  obtain ⟨places, link, input⟩ := same
  refine ⟨places, link, ?_⟩
  simp only [publicEncoding, places.2.2.2.2, places.2.2.2.1, input]

theorem ProtectedEq.reference {a b : Invocation} (same : ProtectedEq a b) :
    modeledReference a = modeledReference b := by
  obtain ⟨places, _, input⟩ := same
  simp only [modeledReference, places.2.2.2.2, input]

end Snappy.UncompressBlock.RISCV64
