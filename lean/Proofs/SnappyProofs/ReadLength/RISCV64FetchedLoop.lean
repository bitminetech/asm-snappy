import SnappyProofs.ReadLength.RISCV64FetchedGroup
import SnappyProofs.ReadLength.RISCV64Loop

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

def loopTarget (s : CPU) (fuel : Nat) (remaining : List UInt8) : Nat :=
  if (Snappy.ReadLength.scan fuel (s.reg 14#5).toNat remaining).isSome then 60 else 70

private theorem byteEvents_match {s : CPU} {call : CallState}
    {fuel offset : Nat} {byte : UInt8}
    (source : s.reg 12#5 = call.call.input.base)
    (cursor : s.reg 16#5 = BitVec.ofNat 64 offset)
    (fifth : s.reg 15#5 = 28#64 ↔ fuel = 0)
    (byteNat : (byteValue call.memory s).toNat = byte.toNat) :
    byteGroupEvents call.call.codeBase s call.memory =
      loopGroup call.call.codeBase call.call.input.base offset (fuel == 0) (some byte) := by
  by_cases isLast : fuel = 0
  · have endRegister := fifth.mpr isLast
    by_cases oversized : 16 ≤ byte.toNat <;> by_cases done : byte.toNat < 128 <;>
      simp [byteGroupEvents, groupPrefixEvents, loopGroup, sites, payloadEvents, groupOverflow,
        byteAddress, cursor, source, endRegister, byteNat, isLast, oversized, done]
  · have ordinary : s.reg 15#5 ≠ 28#64 := fun eq => isLast (fifth.mp eq)
    by_cases done : byte.toNat < 128 <;>
      simp [byteGroupEvents, groupPrefixEvents, loopGroup, sites, payloadEvents, groupOverflow,
        byteAddress, cursor, source, ordinary, byteNat, isLast, done]

set_option maxHeartbeats 15000000 in
/-- All iterations retire instructions fetched from the installed image.
The path is the public prefix schedule, and its terminal PC, accumulated
value and byte count implement the EthLib preamble scan. -/
theorem loopFetched {call : CallState} (entry : Entry call) (policy : ReadOnlyFetchGrants call)
    (grants : AccessGrants call) (fuel : Nat) (m : RegisterMachine) (s : CPU) (offset : Nat)
    (remaining : List UInt8) (here : ReadOnlyCursor call m s 10)
    (positive : 0 < fuel) (budget : offset + fuel = 5)
    (input : loopInput s call.memory offset remaining)
    (source : s.reg 12#5 = call.call.input.base)
    (count : (s.reg 13#5).toNat = call.call.bytes.length)
    (shift : (s.reg 15#5).toNat = 7 * offset) (low : (s.reg 14#5).toNat < 2 ^ (7 * offset)) :
    ∃ t v, FetchedPath call.call.codeBase
      (loopSchedule call.call.codeBase call.call.input.base fuel offset remaining) m t ∧
      ReadOnlyCursor call t v (loopTarget s fuel remaining) ∧ groupFrame s v ∧
      loopResult call.call.codeBase s v fuel offset remaining := by
  induction fuel generalizing m s offset remaining with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨cursor, size, bytes⟩ := input
    have small : offset ≤ 4 := by omega
    cases remaining with
    | nil =>
      obtain ⟨t, ran, viewed⟩ := atBounds entry policy here
      let v := branchView s 16#5 13#5 60 .BGEU
      have outside : ¬(s.reg 16#5).toNat < (s.reg 13#5).toNat := by simp [cursor, size]
      rw [ite_eq_right outside] at viewed
      exact ⟨t, v, .step ran (.refl _ _), viewed, ⟨rfl, rfl, rfl, rfl⟩, viewed.pc⟩
    | cons byte rest =>
      have within : (s.reg 16#5).toNat < call.call.bytes.length := by rw [← count]; simp [cursor, size]
      obtain ⟨t, v, head, ready, frame, result⟩ :=
        byteGroupFetched entry policy grants here source count within
      have cursorWord : s.reg 16#5 = BitVec.ofNat 64 offset :=
        BitVec.eq_of_toNat_eq (by rw [cursor, BitVec.toNat_ofNat]; omega)
      have byteNat : (byteValue call.memory s).toNat = byte.toNat := by
        unfold byteValue byteAddress
        rw [cursorWord]
        have fetched := bytes 0 byte rfl
        rw [Nat.add_zero] at fetched
        rw [fetched]
        simp
      have fifth : s.reg 15#5 = 28#64 ↔ fuel = 0 := by
        constructor
        · intro eq
          rw [eq] at shift
          change 28 = _ at shift
          omega
        · intro zero
          apply BitVec.eq_of_toNat_eq
          change (s.reg 15#5).toNat = 28
          omega
      have overflowEq : groupOverflow s call.memory ↔ fuel = 0 ∧ 16 ≤ byte.toNat := by
        unfold groupOverflow
        rw [fifth, byteNat]
      rw [byteEvents_match source cursorWord fifth byteNat] at head
      change _ ∧ (if groupOverflow s call.memory then _ else _) at result
      obtain ⟨used, result⟩ := result
      have usedNext : (v.reg 16#5).toNat = offset + 1 := by
        rw [used, BitVec.toNat_add, cursor]
        change (offset + 1) % 2 ^ 64 = _
        omega
      have digitMask : (127 : Addr) = 0x7f#64 := by decide +kernel
      have masked : ((s.reg 15#5).setWidth 6).toNat = 7 * offset := by
        rw [BitVec.toNat_setWidth, shift]
        exact Nat.mod_eq_of_lt (by omega)
      by_cases overflow : fuel = 0 ∧ 16 ≤ byte.toNat
      · have refused := overflowEq.mpr overflow
        rw [ite_eq_left refused] at result
        simp only [byteGroupTarget, ite_eq_left refused] at ready
        refine ⟨t, v, ?_, ?_, frame, ?_⟩
        · simpa only [loopSchedule, ite_eq_left overflow, List.append_nil] using head
        · simpa only [loopTarget, Snappy.ReadLength.scan, ite_eq_left overflow,
            Option.isSome_none, Bool.false_eq_true, ite_false] using ready
        · simpa only [loopResult, Snappy.ReadLength.scan, ite_eq_left overflow] using result
      · have safe : ¬groupOverflow s call.memory := fun h => overflow (overflowEq.mp h)
        rw [ite_eq_right safe] at result
        obtain ⟨value, result⟩ := result
        have combined : (v.reg 14#5).toNat =
            (s.reg 14#5).toNat + (byte.toNat % 128) * 2 ^ (7 * offset) := by
          rw [value, masked, digitMask]
          exact (Snappy.ReadLength.combine_value _ _ offset small low).trans (by rw [byteNat])
        rw [byteNat] at result
        have current : 4 - fuel = offset := by omega
        by_cases last : byte.toNat < 128
        · rw [ite_eq_left last] at result
          simp only [byteGroupTarget, ite_eq_right safe, byteNat, ite_eq_left last] at ready
          refine ⟨t, v, ?_, ?_, frame, ?_⟩
          · simpa only [loopSchedule, ite_eq_right overflow, ite_eq_left last, List.append_nil] using head
          · simpa only [loopTarget, Snappy.ReadLength.scan, ite_eq_right overflow, ite_eq_left last,
              Option.isSome_some, ite_true] using ready
          · simp only [loopResult, Snappy.ReadLength.scan, ite_eq_right overflow, ite_eq_left last, current]
            exact ⟨result, combined, by rw [usedNext]; simp⟩
        · rw [ite_eq_right last] at result
          obtain ⟨back, advanced⟩ := result
          simp only [byteGroupTarget, ite_eq_right safe, byteNat, ite_eq_right last] at ready
          have more : 0 < fuel := by omega
          have nextShift : (v.reg 15#5).toNat = 7 * (offset + 1) := by
            rw [advanced, BitVec.toNat_add, shift]
            change (7 * offset + 7) % 2 ^ 64 = _
            omega
          have nextLow : (v.reg 14#5).toNat < 2 ^ (7 * (offset + 1)) := by
            rw [combined]
            have digit : byte.toNat % 128 < 128 := Nat.mod_lt _ (by decide)
            rcases (show offset = 0 ∨ offset = 1 ∨ offset = 2 ∨ offset = 3 ∨ offset = 4 by omega)
              with rfl | rfl | rfl | rfl | rfl <;> simp at low ⊢ <;> omega
          have nextInput : loopInput v call.memory (offset + 1) rest := by
            refine ⟨usedNext, by rw [frame.2.1, size]; simp; omega, ?_⟩
            intro j b picked
            have present := bytes (j + 1) b picked
            rw [frame.1]
            simpa only [Nat.add_assoc, Nat.add_comm 1 j] using present
          obtain ⟨final, w, tail, terminal, finalFrame, outcome⟩ :=
            ih t v (offset + 1) rest ready more (by omega) nextInput
              (frame.1.trans source) (by rw [frame.2.1, count]) nextShift nextLow
          have kept : groupFrame s w :=
            ⟨finalFrame.1.trans frame.1, finalFrame.2.1.trans frame.2.1,
              finalFrame.2.2.1.trans frame.2.2.1, finalFrame.2.2.2.trans frame.2.2.2⟩
          refine ⟨final, w, ?_, ?_, kept, ?_⟩
          · simpa only [loopSchedule, ite_eq_right overflow, ite_eq_right last] using head.append tail
          · unfold loopTarget at terminal ⊢
            rw [combined] at terminal
            simpa only [Snappy.ReadLength.scan, ite_eq_right overflow, ite_eq_right last, current] using terminal
          · unfold loopResult at outcome ⊢
            rw [combined] at outcome
            simp only [Snappy.ReadLength.scan, ite_eq_right overflow, ite_eq_right last, current]
            cases scan : Snappy.ReadLength.scan fuel
                ((s.reg 14#5).toNat + byte.toNat % 128 * 2 ^ (7 * offset)) rest with
            | none => simpa only [scan] using outcome
            | some pair =>
              obtain ⟨n, suffix⟩ := pair
              simp only [scan] at outcome
              obtain ⟨done, result, counted⟩ := outcome
              have ⟨drop, _⟩ := Snappy.ReadLength.scan_some_suffix scan
              have bounded : suffix.length ≤ rest.length := by simp [drop]
              refine ⟨done, result, ?_⟩
              simp only [List.length_cons]
              omega

end Snappy.ReadLength.RISCV64
