import SnappyProofs.ReadLength.RISCV64GroupTail
import SnappyProofs.ReadLength.RISCV64Overflow

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

def groupOverflow (s : CPU) (memory : Memory) : Prop :=
  s.reg 15#5 = 28#64 ∧ 16 ≤ (byteValue memory s).toNat

instance (s : CPU) (memory : Memory) : Decidable (groupOverflow s memory) :=
  inferInstanceAs (Decidable (s.reg 15#5 = 28#64 ∧ 16 ≤ (byteValue memory s).toNat))

def byteGroupSlots (s : CPU) (memory : Memory) : List Slot :=
  bytePrefixSlots ++ (if s.reg 15#5 = 28#64 then overflowSlots else []) ++
    if groupOverflow s memory then [] else
      combineSlots ++ [continuationSlot] ++
        if (byteValue memory s).toNat < 128 then [] else continueSlots

def groupFrame (start finish : CPU) : Prop :=
  finish.reg 12#5 = start.reg 12#5 ∧ finish.reg 13#5 = start.reg 13#5 ∧
  finish.reg 11#5 = start.reg 11#5 ∧ finish.reg 1#5 = start.reg 1#5

def byteGroupResult (s v : CPU) (memory : Memory) (base : Addr) : Prop :=
  v.reg 16#5 = s.reg 16#5 + 1#64 ∧
  if groupOverflow s memory then v.pc = base + 70#64 else
    v.reg 14#5 = s.reg 14#5 ||| ((byteValue memory s &&& (127 : Addr)) <<< ((s.reg 15#5).setWidth 6).toNat) ∧
    if (byteValue memory s).toNat < 128 then v.pc = base + 60#64 else
      v.pc = base + 10#64 ∧ v.reg 15#5 = s.reg 15#5 + 7#64

private theorem arrived {s v : CPU} {memory : Memory} {base : Addr}
    (pc : v.pc = (if groupOverflow s memory then base + 70#64 else base + 36#64))
    (a16 : v.reg 16#5 = s.reg 16#5 + 1#64) (a14 : v.reg 14#5 = s.reg 14#5)
    (a15 : v.reg 15#5 = s.reg 15#5) (a17 : v.reg 17#5 = byteValue memory s)
    (frame : groupFrame s v) {m : RegisterMachine} (regs : RegistersAgree m v)
    (misa : m.regs.get? .misa = some 0x800000000014112d)
    (successAligned : pcEven (base + 60#64)) (loopAligned : pcEven (base + 10#64)) :
    ∃ t final, DecodedPath
      (if groupOverflow s memory then [] else
        combineSlots ++ [continuationSlot] ++
          if (byteValue memory s).toNat < 128 then [] else continueSlots) m t ∧
      RegistersAgree t final ∧ t.mem = m.mem ∧ SystemRegistersAgree m t ∧
      groupFrame s final ∧ byteGroupResult s final memory base := by
  by_cases reject : groupOverflow s memory
  · rw [ite_eq_left reject] at pc ⊢
    refine ⟨m, v, .refl _, regs, rfl, (fun _ _ => rfl), frame, a16, ?_⟩
    rwa [ite_eq_left reject]
  · rw [ite_eq_right reject] at pc ⊢
    obtain ⟨t, final, path, finalRegs, mem, env, fp, value, used, shift, s12, s13, s11, s1⟩ :=
      groupTailRun m v base regs pc misa successAligned loopAligned
    refine ⟨t, final, ?_, finalRegs, mem, env,
      ⟨s12.trans frame.1, s13.trans frame.2.1, s11.trans frame.2.2.1, s1.trans frame.2.2.2⟩,
      used.trans a16, ?_⟩
    · simpa only [valueSlots, a17] using path
    · rw [ite_eq_right reject]
      have payload : newPayload v =
          (byteValue memory s &&& (127 : Addr)) <<< ((s.reg 15#5).setWidth 6).toNat := by
        change (v.reg 17#5 &&& (127 : Addr)) <<< ((v.reg 15#5).setWidth 6).toNat = _
        rw [a17, a15]
      rw [value, a14, payload]
      refine ⟨rfl, ?_⟩
      rw [a17] at fp shift
      by_cases terminates : (byteValue memory s).toNat < 128
      · rw [ite_eq_left terminates] at fp ⊢
        exact fp
      · rw [ite_eq_right terminates] at fp shift ⊢
        exact ⟨fp, shift.trans (congrArg (· + 7#64) a15)⟩

theorem byteGroupRun (m : RegisterMachine) (s : CPU) (memory : Memory) (base : Addr)
    (regs : RegistersAgree m s) (ram : RAMAgrees memory m) (pc : s.pc = base + 10#64)
    (misa : m.regs.get? .misa = some 0x800000000014112d)
    (within : (s.reg 16#5).toNat < (s.reg 13#5).toNat)
    (refusalAligned : pcEven (base + 70#64)) (combineAligned : pcEven (base + 36#64))
    (successAligned : pcEven (base + 60#64)) (loopAligned : pcEven (base + 10#64))
    (readable : ∀ t, t.mem = m.mem → SystemRegistersAgree m t →
      let v := branchView s 16 13 60 .BGEU
      ReadGrant memory (seeded (addressState t v) (addressView v) 4) (byteAddress s) 1) :
    ∃ t v, DecodedPath (byteGroupSlots s memory) m t ∧ RegistersAgree t v ∧ t.mem = m.mem ∧
      SystemRegistersAgree m t ∧ groupFrame s v ∧ byteGroupResult s v memory base := by
  have rangeAligned : pcEven (s.pc + 60#64) := by rw [pc, BitVec.add_assoc]; exact refusalAligned
  have fifthAligned : pcEven (s.pc + 26#64) := by rw [pc, BitVec.add_assoc]; exact combineAligned
  obtain ⟨a, av, first, aRegs, aMem, aEnv, ap, a17, a14, a15, a16, a12, a13, a11, a1⟩ :=
    bytePrefixRun m s memory regs ram misa within rangeAligned fifthAligned readable
  have isa := (aEnv .misa (by unfold IsSystemRegister; decide +kernel)).trans misa
  by_cases fifth : s.reg 15#5 = 28#64
  · rw [ite_eq_left fifth, pc, BitVec.add_assoc] at ap
    obtain ⟨b, bv, middle, bRegs, bMem, bEnv, bp, b17, b14, b15, b16, b12, b13, b11, b1⟩ :=
      overflowRun a av base aRegs ap isa refusalAligned
    have loaded : bv.reg 17#5 = byteValue memory s := b17.trans a17
    have checked : bv.pc = (if groupOverflow s memory then base + 70#64 else base + 36#64) := by
      simpa only [groupOverflow, fifth, true_and, a17] using bp
    have isa' := (bEnv .misa (by unfold IsSystemRegister; decide +kernel)).trans isa
    obtain ⟨t, v, tail, vRegs, vMem, vEnv, frame, result⟩ :=
      arrived checked (b16.trans a16) (b14.trans a14) (b15.trans a15) loaded
        ⟨b12.trans a12, b13.trans a13, b11.trans a11, b1.trans a1⟩ bRegs isa' successAligned loopAligned
    refine ⟨t, v, ?_, vRegs, vMem.trans (bMem.trans aMem), aEnv.trans (bEnv.trans vEnv), frame, result⟩
    simpa only [byteGroupSlots, ite_eq_left fifth] using (first.append middle).append tail
  · rw [ite_eq_right fifth, pc, BitVec.add_assoc] at ap
    have denied : ¬groupOverflow s memory := fun h => fifth h.1
    have checked : av.pc = (if groupOverflow s memory then base + 70#64 else base + 36#64) := by
      rwa [ite_eq_right denied]
    obtain ⟨t, v, tail, vRegs, vMem, vEnv, frame, result⟩ :=
      arrived checked a16 a14 a15 a17 ⟨a12, a13, a11, a1⟩ aRegs isa successAligned loopAligned
    refine ⟨t, v, ?_, vRegs, vMem.trans aMem, aEnv.trans vEnv, frame, result⟩
    simpa only [byteGroupSlots, ite_eq_right fifth, List.append_nil] using first.append tail

end Snappy.ReadLength.RISCV64
