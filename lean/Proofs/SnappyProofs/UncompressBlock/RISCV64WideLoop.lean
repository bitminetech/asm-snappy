import SnappyProofs.UncompressBlock.RISCV64WideFinish

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)

def packInput (input : List UInt8) : Nat → Nat → Nat → Addr → Addr
  | 0, _, _, word => word
  | n + 1, pos, lane, word =>
    packInput input n (pos + 1) (lane + 1)
      (word ||| ((input[pos]?.getD 0).toBitVec.zeroExtend 64 <<< (8 * lane)))

def wideLoopSchedule (place : Placement) : Nat → Nat → List Event
  | 0, _ => []
  | count + 1, consumed => wideByteSchedule place consumed ++ wideLoopSchedule place count (consumed + 1)

theorem replay_wide_loop {call : Invocation} {current : View} {consumed lane count : Nat}
    {produced : ByteArray} (entry : Entry call) (p : Position call current consumed produced)
    (pc : current.registers.pc = addressAt call.place.code 64)
    (counter : current.registers.reg 7 = BitVec.ofNat 64 (count + 1))
    (shift : current.registers.reg 29 = BitVec.ofNat 64 (8 * lane))
    (width : lane + count + 1 ≤ 4) (available : consumed + count + 1 ≤ call.place.source.size) :
    ∃ next trace, trace.length = 7 * (count + 1) ∧
      trace = wideLoopSchedule call.place (count + 1) consumed ∧
      ScopedPath call.place trace current.machine next.machine ∧
      Position call next (consumed + (count + 1)) produced ∧
      next.registers.pc = addressAt call.place.code 86 ∧
      next.registers.reg 6 = packInput call.place.input (count + 1) consumed lane (current.registers.reg 6) := by
  induction count generalizing current consumed lane with
  | zero =>
    obtain ⟨next, trace, size, stepSchedule, path, pos, target, packed, _, _⟩ := replay_wide_step entry p pc (by omega)
    have index : consumed < call.place.input.length := by rw [entry.inputSize]; omega
    have amount : ((current.registers.reg 29).setWidth 6).toNat = 8 * lane := by
      rw [shift, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 8 * lane < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * lane < 2 ^ 6)]
    rw [amount] at packed
    refine ⟨next, trace, by omega, by simpa [wideLoopSchedule] using stepSchedule, path, pos, ?_, ?_⟩
    · have last : current.registers.reg 7 = 1#64 := counter
      rwa [ite_eq_left last] at target
    · simpa [packInput, List.getElem?_eq_getElem index] using packed
  | succ count ih =>
    obtain ⟨next, trace, size, stepSchedule, path, pos, target, packed, amount, remaining⟩ := replay_wide_step entry p pc (by omega)
    have index : consumed < call.place.input.length := by rw [entry.inputSize]; omega
    have amountNat : ((current.registers.reg 29).setWidth 6).toNat = 8 * lane := by
      rw [shift, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 8 * lane < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * lane < 2 ^ 6)]
    have notLast : current.registers.reg 7 ≠ 1#64 := by
      intro same
      rw [counter] at same
      have eq := congrArg BitVec.toNat same
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : count + 1 + 1 < 2 ^ 64)] at eq
      change count + 1 + 1 = 1 at eq
      omega
    rw [ite_eq_right notLast] at target
    rw [amountNat] at packed
    have nextCount : next.registers.reg 7 = BitVec.ofNat 64 (count + 1) := by
      rw [remaining, counter]
      change BitVec.ofNat 64 (count + 1 + 1) - BitVec.ofNat 64 1 = _
      rw [BitVec.ofNat_sub_ofNat_of_le (count + 1 + 1) 1 (show 1 < 2 ^ 64 by decide) (by omega)]
      rfl
    have nextShift : next.registers.reg 29 = BitVec.ofNat 64 (8 * (lane + 1)) := by
      rw [amount, shift, Nat.mul_succ, BitVec.ofNat_add]
      rfl
    obtain ⟨final, tail, tailSize, tailSchedule, tailPath, endPos, endPC, finalWord⟩ :=
      ih pos target nextCount nextShift (by omega) (by omega)
    refine ⟨final, trace ++ tail, ?_, ?_, path.append tailPath, ?_, endPC, ?_⟩
    · rw [List.length_append, size, tailSize]
      omega
    · rw [stepSchedule, tailSchedule]
      rfl
    · rwa [show consumed + (count + 1 + 1) = consumed + 1 + (count + 1) by omega]
    · rw [finalWord, packed]
      simp [packInput, List.getElem?_eq_getElem index]

end Snappy.UncompressBlock.RISCV64
