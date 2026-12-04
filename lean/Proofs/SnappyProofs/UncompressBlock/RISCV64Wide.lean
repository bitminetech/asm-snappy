import SnappyProofs.UncompressBlock.RISCV64WideLoop

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)

def wideLengthSchedule (place : Placement) (consumed width : Nat) : List Event :=
  wideStartSchedule place consumed width ++
    if consumed + width ≤ place.source.size then
      wideLoopSchedule place width consumed ++ [scheduled place.code 86]
    else []

theorem replay_wide_length {call : Invocation} {current : View} {consumed lengthCode : Nat}
    {produced : ByteArray} (entry : Entry call) (p : Position call current consumed produced)
    (pc : current.registers.pc = addressAt call.place.code 48)
    (count : current.registers.reg 6 = BitVec.ofNat 64 lengthCode)
    (wide : 60 ≤ lengthCode) (small : lengthCode < 64) :
    let width := lengthCode - 59
    ∃ next trace, trace = wideLengthSchedule call.place consumed width ∧ ScopedPath call.place trace current.machine next.machine ∧
      (if consumed + width ≤ call.place.source.size then
        trace.length = 7 * width + 6 ∧ Position call next (consumed + width) produced ∧
        next.registers.pc = addressAt call.place.code 88 ∧
        next.registers.reg 6 = packInput call.place.input width consumed 0 0 + 1
      else trace.length = 3 ∧ AtRefusal call next) := by
  obtain ⟨mid, head, headSchedule, executed, guard⟩ := replay_wide_start entry p pc count wide small
  let width := lengthCode - 59
  by_cases fits : consumed + width ≤ call.place.source.size
  · rw [ite_eq_left fits] at guard
    obtain ⟨size, position, pc64, counter, empty, shift⟩ := guard
    have enough : consumed + ((width - 1) + 1) ≤ call.place.source.size := by
      have : width > 0 := by dsimp [width]; omega
      omega
    have atMost : (0 : Nat) + (width - 1) + 1 ≤ 4 := by dsimp [width]; omega
    have toCount : width - 1 + 1 = width := by dsimp [width]; omega
    have counted : mid.registers.reg 7 = BitVec.ofNat 64 (width - 1 + 1) := by
      rw [toCount]
      exact counter
    obtain ⟨atEnd, body, scanned, bodySchedule, scan, outPos, pc86, result⟩ :=
      replay_wide_loop entry position pc64 counted (lane := 0) shift atMost enough
    obtain ⟨next, tail, tSize, tailSchedule, done, donePosition, pc88, length⟩ :=
      replay_wide_finish entry outPos pc86
    rw [toCount] at scanned result donePosition bodySchedule
    refine ⟨next, (head ++ body) ++ tail, ?_, (executed.append scan).append done, ?_⟩
    · rw [wideLengthSchedule, ite_eq_left fits, headSchedule, bodySchedule, tailSchedule, List.append_assoc]
    rw [ite_eq_left fits]
    refine ⟨?_, donePosition, pc88, length.trans (congrArg (· + 1) (result.trans ?_))⟩
    · rw [List.length_append, List.length_append, size, scanned, tSize]
      omega
    · rw [empty]
  · rw [ite_eq_right fits] at guard
    exact ⟨mid, head, by rw [wideLengthSchedule, ite_eq_right fits, List.append_nil, headSchedule],
      executed, by rwa [ite_eq_right fits]⟩

end Snappy.UncompressBlock.RISCV64
