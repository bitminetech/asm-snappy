import SnappyProofs.ReadLength.RISCV64GroupPrefix

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

def overflowSlots : List Slot :=
  [(2, .C_LI (16, .Regidx 5)), (4, .BTYPE (38, .Regidx 5, .Regidx 17, .BGEU))]

/-- Retire the fifth-byte range check. The original byte is compared
before any seven-bit mask can hide an over-wide preamble. -/
theorem overflowRun (m : RegisterMachine) (s : CPU) (base : Addr)
    (regs : RegistersAgree m s) (pc : s.pc = base + 30#64)
    (misa : m.regs.get? .misa = some 0x800000000014112d)
    (aligned : pcEven (base + 70#64)) :
    ∃ t v, DecodedPath overflowSlots m t ∧ RegistersAgree t v ∧ t.mem = m.mem ∧
      SystemRegistersAgree m t ∧
      v.pc = (if 16 ≤ (s.reg 17#5).toNat then base + 70#64 else base + 36#64) ∧
      v.reg 17#5 = s.reg 17#5 ∧ v.reg 14#5 = s.reg 14#5 ∧
      v.reg 15#5 = s.reg 15#5 ∧ v.reg 16#5 = s.reg 16#5 ∧
      v.reg 12#5 = s.reg 12#5 ∧ v.reg 13#5 = s.reg 13#5 ∧
      v.reg 11#5 = s.reg 11#5 ∧ v.reg 1#5 = s.reg 1#5 := by
  let a := afterWrite m s 2 5 16
  let av := afterWriteView s 2 5 16
  have aAgree : RegistersAgree a av := afterWrite_agrees regs 2 5 16
  have first := retireLoadImmediate m s regs 5 16
  have cast : ((16 : BitVec 6).signExtend 12).signExtend 64 = (16 : Addr) := by decide +kernel
  rw [cast] at first
  have aEnv := afterWrite_system m s 2 5 16
  have isa := (aEnv .misa (by unfold IsSystemRegister; decide +kernel)).trans misa
  have target : av.pc + (38 : BitVec 13).signExtend 64 = base + 70#64 := by
    simp [av, afterWriteView, pc, BitVec.add_assoc]
  obtain ⟨b, branch, bRegs, bMem, env⟩ :=
    branchRun aAgree 17 5 38 .BGEU (target.symm ▸ aligned) isa
  let v := branchView av 17 5 38 .BGEU
  have a5 : av.reg 5#5 = 16#64 := by rfl
  have a17 : av.reg 17#5 = s.reg 17#5 := by rfl
  have ap : av.pc = base + 32#64 := by
    simp [av, afterWriteView, pc, BitVec.add_assoc]
  refine ⟨b, v, .step first branch, bRegs, bMem.trans (afterWrite_mem m s 2 5 16), aEnv.trans env, ?_⟩
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change (branchView av 17 5 38 .BGEU).pc = _
  simp only [overflowPC av a5, ap, a17, BitVec.add_assoc]
  rfl

end Snappy.ReadLength.RISCV64
