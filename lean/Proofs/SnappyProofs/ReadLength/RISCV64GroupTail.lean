import SnappyProofs.ReadLength.RISCV64GroupPrefix
import SnappyProofs.ReadLength.RISCV64Value

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

def continuationSlot : Slot := (4, .BTYPE (8, .Regidx 6, .Regidx 17, .BLTU))
def continueSlots : List Slot := [(2, .C_ADDI (7, .Regidx 15)), (2, .C_J (-24))]

def valueSlots (s : CPU) : List Slot :=
  combineSlots ++ [continuationSlot] ++
    if (s.reg 17#5).toNat < 128 then [] else continueSlots

/-- Once the byte passes the optional fifth-group check, the leaf retires
the payload arithmetic and decides whether to publish or continue. -/
theorem groupTailRun (m : RegisterMachine) (s : CPU) (base : Addr)
    (regs : RegistersAgree m s) (pc : s.pc = base + 36#64)
    (misa : m.regs.get? .misa = some 0x800000000014112d)
    (successAligned : pcEven (base + 60#64)) (loopAligned : pcEven (base + 10#64)) :
    ∃ t v, DecodedPath (valueSlots s) m t ∧ RegistersAgree t v ∧ t.mem = m.mem ∧
      SystemRegistersAgree m t ∧
      v.pc = (if (s.reg 17#5).toNat < 128 then base + 60#64 else base + 10#64) ∧
      v.reg 14#5 = s.reg 14#5 ||| newPayload s ∧ v.reg 16#5 = s.reg 16#5 ∧
      v.reg 15#5 = (if (s.reg 17#5).toNat < 128 then s.reg 15#5 else s.reg 15#5 + 7#64) ∧
      v.reg 12#5 = s.reg 12#5 ∧ v.reg 13#5 = s.reg 13#5 ∧
      v.reg 11#5 = s.reg 11#5 ∧ v.reg 1#5 = s.reg 1#5 := by
  obtain ⟨a, av, combined, aAgree, aMem, aEnv, ap, a14, a17, a15, a16, a6, a12, a13, a11, a1⟩ :=
    combineRun m s regs
  have isa := (aEnv .misa (by unfold IsSystemRegister; decide +kernel)).trans misa
  have destination : av.pc + (8 : BitVec 13).signExtend 64 = base + 60#64 := by
    rw [ap, pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  obtain ⟨b, decidePath, bRegs, bMem, bEnv⟩ :=
    branchRun aAgree 17 6 8 .BLTU (destination.symm ▸ successAligned) isa
  let bv := branchView av 17 6 8 .BLTU
  have bPC : bv.pc = (if (s.reg 17#5).toNat < 128 then base + 60#64 else base + 56#64) := by
    change (branchView av 17 6 8 .BLTU).pc = _
    simp only [continuationPC av a6, show av.reg 17#5 = s.reg 17#5 from a17,
      ap, pc, BitVec.add_assoc]
    rfl
  have env := aEnv.trans bEnv
  have first := combined.append decidePath
  by_cases final : (s.reg 17#5).toNat < 128
  · rw [ite_eq_left final] at bPC
    refine ⟨b, bv, ?_, bRegs, bMem.trans aMem, env, ?_⟩
    · simpa only [valueSlots, continuationSlot, ite_eq_left final, List.append_nil] using first
    · exact ⟨by rwa [ite_eq_left final], a14, a16, by rwa [ite_eq_left final], a12, a13, a11, a1⟩
  · rw [ite_eq_right final] at bPC
    have aligned : pcEven (bv.pc - 46#64) := by
      rw [bPC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      exact loopAligned
    have branchIsa := (env .misa (by unfold IsSystemRegister; decide +kernel)).trans misa
    obtain ⟨t, v, repeatPath, regs, mem, system, vp, v15, v16, v14, v12, v13, v11, v1⟩ :=
      advanceRun bRegs branchIsa aligned
    refine ⟨t, v, ?_, regs, mem.trans (bMem.trans aMem), env.trans system, ?_⟩
    · simpa only [valueSlots, continuationSlot, continueSlots, ite_eq_right final] using first.append repeatPath
    · rw [bPC, BitVec.sub_eq_add_neg, BitVec.add_assoc] at vp
      simp only [ite_eq_right final]
      exact ⟨vp, v14.trans a14, v16.trans a16, by rw [v15]; exact congrArg (· + 7#64) a15,
        v12.trans a12, v13.trans a13, v11.trans a11, v1.trans a1⟩

end Snappy.ReadLength.RISCV64
