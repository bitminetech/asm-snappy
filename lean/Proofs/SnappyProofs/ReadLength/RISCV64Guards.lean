import SnappyProofs.ReadLength.RISCV64Arithmetic

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

def branchView (s : CPU) (r q : Reg) (delta : BitVec 13) (op : bop) : CPU :=
  afterBranchView s (branchTaken op (s.reg r) (s.reg q)) (delta.signExtend 64)

theorem branchRun {m : RegisterMachine} {s : CPU} (regs : RegistersAgree m s)
    (r q : Reg) (delta : BitVec 13) (op : bop)
    (aligned : Sail.BitVec.access (s.pc + delta.signExtend 64) 0 = 0#1)
    (misa : m.regs.get? .misa = some 0x800000000014112d) :
    ∃ t, DecodedPath [(4, .BTYPE (delta, .Regidx q, .Regidx r, op))] m t ∧
      RegistersAgree t (branchView s r q delta op) ∧ t.mem = m.mem ∧ SystemRegistersAgree m t := by
  have kept := SystemRegistersAgree.setNextPC m (s.pc + 4#64) .misa (by unfold IsSystemRegister; decide +kernel)
  let taken := branchTaken op (s.reg r) (s.reg q)
  let d := delta.signExtend 64
  have ran := retireBranch m s regs r q delta op 0x800000000014112d aligned (kept.trans misa) (by decide +kernel)
  exact ⟨afterBranch m s taken d, .step ran (.refl _), afterBranch_agrees regs taken d,
    afterBranch_mem m s taken d, afterBranch_system m s taken d⟩

theorem boundsPC (s : CPU) : (branchView s 16 13 60 .BGEU).pc =
    if (s.reg 16#5).toNat < (s.reg 13#5).toNat then s.pc + 4#64 else s.pc + 60#64 := by
  by_cases within : (s.reg 16#5).toNat < (s.reg 13#5).toNat
  · have reverse : ¬(s.reg 13#5).toNat ≤ (s.reg 16#5).toNat := by omega
    simp [branchView, afterBranchView, branchTaken, reverse, within]
  · have reverse : (s.reg 13#5).toNat ≤ (s.reg 16#5).toNat := by omega
    simp [branchView, afterBranchView, branchTaken, reverse, within]

theorem continuationPC (s : CPU) (h : s.reg 6#5 = 128#64) :
    (branchView s 17 6 8 .BLTU).pc =
      if (s.reg 17#5).toNat < 128 then s.pc + 8#64 else s.pc + 4#64 := by
  simp [branchView, afterBranchView, branchTaken, h]

theorem overflowPC (s : CPU) (h : s.reg 5#5 = 16#64) :
    (branchView s 17 5 38 .BGEU).pc =
      if 16 ≤ (s.reg 17#5).toNat then s.pc + 38#64 else s.pc + 4#64 := by
  simp [branchView, afterBranchView, branchTaken, h]

theorem fifthPC (s : CPU) (h : s.reg 5#5 = 28#64) :
    (branchView s 15 5 10 .BNE).pc =
      if s.reg 15#5 = 28#64 then s.pc + 4#64 else s.pc + 10#64 := by
  by_cases fifth : s.reg 15#5 = 28#64 <;> simp [branchView, afterBranchView, branchTaken, h, fifth]

end Snappy.ReadLength.RISCV64
