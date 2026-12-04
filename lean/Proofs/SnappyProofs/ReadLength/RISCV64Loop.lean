import SnappyProofs.ReadLength.RISCV64Group

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

def loopInput (s : CPU) (memory : Memory) (offset : Nat) (remaining : List UInt8) : Prop :=
  (s.reg 16#5).toNat = offset ∧ (s.reg 13#5).toNat = offset + remaining.length ∧
  ∀ j b, remaining[j]? = some b →
    memory.read8 (s.reg 12#5 + BitVec.ofNat 64 (offset + j)) = b.toBitVec

/-- Ordinary byte reads in the trusted mapped input region retain their
protection when only the routine's transient registers have changed. -/
def byteGrants (m : RegisterMachine) (memory : Memory) (source : Addr) (count : Nat) : Prop :=
  ∀ t, t.mem = m.mem → SystemRegistersAgree m t →
    ∀ i < count, ReadGrant memory t (source + BitVec.ofNat 64 i) 1

private theorem groupFrame.trans {a b c : CPU} (ab : groupFrame a b) (bc : groupFrame b c) :
    groupFrame a c :=
  ⟨bc.1.trans ab.1, bc.2.1.trans ab.2.1, bc.2.2.1.trans ab.2.2.1, bc.2.2.2.trans ab.2.2.2⟩

private theorem incomingByte {m : RegisterMachine} {s : CPU} {memory : Memory}
    (grants : byteGrants m memory (s.reg 12#5) (s.reg 13#5).toNat)
    (within : (s.reg 16#5).toNat < (s.reg 13#5).toNat) :
    ∀ t, t.mem = m.mem → SystemRegistersAgree m t →
      let v := branchView s 16 13 60 .BGEU
      ReadGrant memory (seeded (addressState t v) (addressView v) 4) (byteAddress s) 1 := by
  intro t tm env v
  let a := addressState t v
  let av := addressView v
  have unchanged : (seeded a av 4).mem = m.mem :=
    (afterWrite_mem t v 4 5 (byteAddress v)).trans tm
  have effects := env.trans ((afterWrite_system t v 4 5 (byteAddress v)).trans
    (SystemRegistersAgree.setNextPC a (av.pc + BitVec.ofNat 64 4)))
  have grant := grants (seeded a av 4) unchanged effects _ within
  have mask : BitVec.ofNat 64 (s.reg 16#5).toNat = s.reg 16#5 := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [mask] at grant
  exact grant

def loopResult (base : Addr) (s t : CPU) (fuel offset : Nat) (remaining : List UInt8) : Prop :=
  match Snappy.ReadLength.scan fuel (s.reg 14#5).toNat remaining with
  | none => t.pc = base + 70#64
  | some (value, suffix) => t.pc = base + 60#64 ∧ (t.reg 14#5).toNat = value ∧
    (t.reg 16#5).toNat = offset + (remaining.length - suffix.length)

set_option maxHeartbeats 6000000 in
/-- Under the ordinary-RAM grants, decoded Sail retirement of the entire
loop agrees with the EthLib preamble scan for every remaining byte list. -/
theorem loopRun (fuel : Nat) (m : RegisterMachine) (s : CPU) (memory : Memory)
    (base : Addr) (offset : Nat) (remaining : List UInt8)
    (regs : RegistersAgree m s) (ram : RAMAgrees memory m) (pc : s.pc = base + 10#64)
    (misa : m.regs.get? .misa = some 0x800000000014112d)
    (refusalAligned : pcEven (base + 70#64)) (combineAligned : pcEven (base + 36#64))
    (successAligned : pcEven (base + 60#64)) (loopAligned : pcEven (base + 10#64))
    (positive : 0 < fuel) (budget : offset + fuel = 5)
    (input : loopInput s memory offset remaining) (shift : (s.reg 15#5).toNat = 7 * offset)
    (low : (s.reg 14#5).toNat < 2 ^ (7 * offset))
    (grants : byteGrants m memory (s.reg 12#5) (s.reg 13#5).toNat) :
    ∃ t v slots, DecodedPath slots m t ∧ RegistersAgree t v ∧ t.mem = m.mem ∧ SystemRegistersAgree m t ∧
      groupFrame s v ∧ loopResult base s v fuel offset remaining := by
  induction fuel generalizing m s offset remaining with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨cursor, size, bytes⟩ := input
    have small : offset ≤ 4 := by omega
    cases remaining with
    | nil =>
      have align : pcEven (s.pc + (60 : BitVec 13).signExtend 64) := by
        rw [pc, BitVec.add_assoc]
        exact refusalAligned
      obtain ⟨t, ran, view, mem, env⟩ := branchRun regs 16 13 60 .BGEU align misa
      let v := branchView s 16 13 60 .BGEU
      have outside : ¬(s.reg 16#5).toNat < (s.reg 13#5).toNat := by simp [cursor, size]
      refine ⟨t, v, [rangeSlot], ran, view, mem, env, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
      change v.pc = base + 70#64
      change (branchView s 16 13 60 .BGEU).pc = _
      rw [boundsPC, ite_eq_right outside, pc, BitVec.add_assoc]
      rfl
    | cons byte rest =>
      have within : (s.reg 16#5).toNat < (s.reg 13#5).toNat := by simp [cursor, size]
      obtain ⟨t, v, head, newRegs, mem, env, frame, result⟩ :=
        byteGroupRun m s memory base regs ram pc misa within refusalAligned combineAligned
          successAligned loopAligned (incomingByte grants within)
      have cursorWord : s.reg 16#5 = BitVec.ofNat 64 offset :=
        BitVec.eq_of_toNat_eq (by rw [cursor, BitVec.toNat_ofNat]; omega)
      have byteNat : (byteValue memory s).toNat = byte.toNat := by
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
      have overflowEq : groupOverflow s memory ↔ fuel = 0 ∧ 16 ≤ byte.toNat := by
        unfold groupOverflow
        rw [fifth, byteNat]
      change _ ∧ (if groupOverflow s memory then _ else _) at result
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
      · rw [ite_eq_left (overflowEq.mpr overflow)] at result
        refine ⟨t, v, byteGroupSlots s memory, head, newRegs, mem, env, frame, ?_⟩
        simpa only [loopResult, Snappy.ReadLength.scan, ite_eq_left overflow] using result
      · have safe : ¬groupOverflow s memory := fun h => overflow (overflowEq.mp h)
        rw [ite_eq_right safe] at result
        obtain ⟨value, result⟩ := result
        have combined : (v.reg 14#5).toNat =
            (s.reg 14#5).toNat + (byte.toNat % 128) * 2 ^ (7 * offset) := by
          rw [value, masked, digitMask]
          exact (Snappy.ReadLength.combine_value _ _ offset small low).trans (by rw [byteNat])
        rw [byteNat] at result
        by_cases last : byte.toNat < 128
        · rw [ite_eq_left last] at result
          refine ⟨t, v, byteGroupSlots s memory, head, newRegs, mem, env, frame, ?_⟩
          have current : 4 - fuel = offset := by omega
          simp only [loopResult, Snappy.ReadLength.scan, ite_eq_right overflow, ite_eq_left last, current]
          exact ⟨result, combined, by rw [usedNext]; simp⟩
        · rw [ite_eq_right last] at result
          obtain ⟨back, advanced⟩ := result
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
          have nextInput : loopInput v memory (offset + 1) rest := by
            refine ⟨usedNext, by rw [frame.2.1, size]; simp; omega, ?_⟩
            intro j b picked
            have present := bytes (j + 1) b picked
            rw [frame.1]
            simpa only [Nat.add_assoc, Nat.add_comm 1 j] using present
          have nextMisa := (env .misa (by unfold IsSystemRegister; decide +kernel)).trans misa
          have nextRam : RAMAgrees memory t := by
            intro a h
            rw [mem]
            exact ram a h
          have nextGrants : byteGrants t memory (v.reg 12#5) (v.reg 13#5).toNat := by
            intro u same system i fits
            rw [frame.1]
            exact grants u (same.trans mem) (env.trans system) i (by simpa only [frame.2.1] using fits)
          obtain ⟨final, w, tailSlots, tail, finalRegs, finalMem, finalEnv, finalFrame, outcome⟩ :=
            ih t v (offset + 1) rest newRegs nextRam back nextMisa more (by omega)
              nextInput nextShift nextLow nextGrants
          refine ⟨final, w, byteGroupSlots s memory ++ tailSlots, head.append tail, finalRegs,
            finalMem.trans mem, env.trans finalEnv, frame.trans finalFrame, ?_⟩
          unfold loopResult at outcome ⊢
          rw [combined] at outcome
          have current : 4 - fuel = offset := by omega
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
