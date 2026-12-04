import SnappyProofs.UncompressBlock.RISCV64LiteralDispatch

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)

def wideStartSchedule (place : Placement) (consumed width : Nat) : List Event :=
  [scheduled place.code 48] ++ rangeSchedule place.code .longField ++
    if consumed + width ≤ place.source.size then [scheduled place.code 60, scheduled place.code 62] else []

theorem replay_wide_start {call : Invocation} {current : View} {consumed lengthCode : Nat}
    {produced : ByteArray} (entry : Entry call) (p : Position call current consumed produced)
    (pc : current.registers.pc = addressAt call.place.code 48)
    (countWord : current.registers.reg 6 = BitVec.ofNat 64 lengthCode)
    (wide : 60 ≤ lengthCode) (limit : lengthCode < 64) :
    ∃ next trace, trace = wideStartSchedule call.place consumed (lengthCode - 59) ∧ ScopedPath call.place trace current.machine next.machine ∧
      (if consumed + (lengthCode - 59) ≤ call.place.source.size then
        trace.length = 5 ∧ Position call next consumed produced ∧
        next.registers.pc = addressAt call.place.code 64 ∧
        next.registers.reg 7 = BitVec.ofNat 64 (lengthCode - 59) ∧
        next.registers.reg 6 = 0 ∧ next.registers.reg 29 = 0
      else trace.length = 3 ∧ AtRefusal call next) := by
  let sized := writeView current 4 7 (current.registers.reg 6 + (-59 : BitVec 12).signExtend 64)
  have count := replay_immediate 7 6 (-59) .ADDI (offset := 48) ⟨rfl, rfl, rfl, rfl⟩ entry p.machine pc
  have pc52 : sized.registers.pc = addressAt call.place.code 52 := by
    rw [writeView_pc, pc]
    exact address_add _ 48 4
  have word : sized.registers.reg 7 = BitVec.ofNat 64 (lengthCode - 59) := by
    rw [writeView_dest _ _ _ _ (by decide), countWord]
    change BitVec.ofNat 64 lengthCode + (-59 : BitVec 64) = _
    rw [← BitVec.ofNat_sub_ofNat_of_le lengthCode 59 (show 59 < 2 ^ 64 by decide) (show 59 ≤ lengthCode by omega)]
    bv_omega
  have sizedPosition : Position call sized consumed produced := by
    apply p.same count.2 rfl
    intro r keep
    apply writeView_other
    intro same
    subst r
    exact (by decide : ¬_) keep
  obtain ⟨checked, guardTrace, guard⟩ := replay_range .longField entry sizedPosition.machine pc52
  have q := sizedPosition.after_range guard
  have refuses : RangeCheck.longField.refuses sized.registers ↔
      call.place.source.size < consumed + (lengthCode - 59) := by
    change (sized.registers.reg 13 - sized.registers.reg 12).toNat < (sized.registers.reg 7).toNat ↔ _
    rw [sizedPosition.inputEnd, sizedPosition.source, distance_nat _ q.inputBound
      (by have := entry.sourceEnd; omega), word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have inputBound := q.inputBound
    omega
  by_cases fits : consumed + (lengthCode - 59) ≤ call.place.source.size
  · have allowed : ¬RangeCheck.longField.refuses sized.registers := by rw [refuses]; omega
    have pc60 : checked.registers.pc = addressAt call.place.code 60 := by
      rw [guard.pc, ite_eq_right allowed]
      rfl
    let clearLength := writeView checked 2 6 0
    have clear := replay_li_compressed 6 0 (offset := 60) ⟨rfl, rfl, rfl, rfl⟩ entry q.machine pc60
    have pc62 : clearLength.registers.pc = addressAt call.place.code 62 := by
      rw [writeView_pc, pc60]
      exact address_add _ 60 2
    let clearShift := writeView clearLength 2 29 0
    have clearSecond := replay_li_compressed 29 0 (offset := 62) ⟨rfl, rfl, rfl, rfl⟩ entry
      (current := clearLength) clear.2 pc62
    have noScratch (r : Reg) (keep : r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ PreservedRegister r) :
        r ≠ 6 ∧ r ≠ 29 := by
      constructor
      · intro eq
        subst r
        exact (by decide : ¬_) keep
      · intro eq
        subst r
        exact (by decide : ¬_) keep
    have qFinal : Position call clearShift consumed produced := by
      apply q.same clearSecond.2 rfl
      intro r keep
      exact (writeView_other _ _ _ _ _ (noScratch r keep).2).trans
        (writeView_other _ _ _ _ _ (noScratch r keep).1)
    refine ⟨clearShift, _, ?_, ((count.1.append guard.replay).append clear.1).append clearSecond.1, ?_⟩
    · rw [wideStartSchedule, ite_eq_left fits, guard.schedule, scheduled_at (data := []) pc rfl,
        scheduled_at (data := []) pc60 rfl, scheduled_at (data := []) pc62 rfl]
      simp only [List.append_assoc]
      rfl

    rw [ite_eq_left fits]
    refine ⟨?_, qFinal, ?_, ?_, ?_, writeView_dest _ _ _ _ (by decide)⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, guard.length]
    · rw [writeView_pc, pc62]
      exact address_add _ 62 2
    · rw [writeView_other _ _ _ _ _ (by decide), writeView_other _ _ _ _ _ (by decide)]
      exact (guard.stable 7 (by decide)).trans word
    · rw [writeView_other _ _ _ _ _ (by decide), writeView_dest _ _ _ _ (by decide)]
  · have denied : RangeCheck.longField.refuses sized.registers := by rw [refuses]; omega
    have pc298 : checked.registers.pc = addressAt call.place.code 298 := by
      rw [guard.pc, ite_eq_left denied]
      rfl
    refine ⟨checked, _, ?_, count.1.append guard.replay, ?_⟩
    · rw [wideStartSchedule, ite_eq_right fits, List.append_nil, guard.schedule, scheduled_at (data := []) pc rfl]

    rw [ite_eq_right fits]
    exact ⟨by simp [guard.length], pc298, q.machine, q.abi⟩

end Snappy.UncompressBlock.RISCV64
