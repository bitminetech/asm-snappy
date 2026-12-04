import SnappyProofs.FrameUncompress.RISCV64CallControl
import SnappyProofs.FrameUncompress.RISCV64LocalControl

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event site)

def rawGateTrace (p : Placement) (size : Nat) : List Event :=
  [site p.code 214 2, site p.code 216 4] ++
    if 65536 < size then [] else [site p.code 220 4]

theorem rawGateReplay {start : Invocation} (entry : Entry start) (before : Cursor start)
    {size quota : Nat} (pc : before.cpu.pc = start.place.code + 214#64)
    (sizeReg : (before.cpu.reg 30).toNat = size) (quotaReg : (before.cpu.reg 31).toNat = quota) :
    ∃ after : Cursor start, Path start.place.code (rawGateTrace start.place size) before.machine after.machine ∧
      after.cpu.pc = start.place.code + BitVec.ofNat 64 (if 65536 < size then 462 else if quota < size then 474 else 224) ∧
      (∀ r : Reg, r ≠ 5 → after.cpu.reg r = before.cpu.reg r) ∧ after.memory = before.memory := by
  let r0 : AtRow 214 2 (.C_LUI (16, .Regidx 5)) := ⟨rfl, rfl, rfl, rfl⟩
  let r1 : AtRow 216 4 (.BTYPE (246, .Regidx 30, .Regidx 5, .BLTU)) := ⟨rfl, rfl, rfl, rfl⟩
  let r2 : AtRow 220 4 (.BTYPE (254, .Regidx 30, .Regidx 31, .BLTU)) := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨a, e0, v0, m0⟩ := limitRow entry before r0 pc
  have apc : a.cpu.pc = start.place.code + 216#64 := advancedPC (offset := 214) (width := 2) pc (by rw [v0]; rfl)
  have value : a.cpu.reg 5 = 65536#64 := by rw [v0]; rfl
  have kept (r : Reg) (h : r ≠ 5) : a.cpu.reg r = before.cpu.reg r := by
    rw [v0]
    change (before.cpu.put 5 65536).reg r = _
    rw [reg_put, ite_eq_right h]
    split
    · rename_i zero
      subst r
      exact (reg_zero before.cpu).symm
    · rfl
  have maxTest : branchTaken .BLTU (a.cpu.reg 5) (a.cpu.reg 30) = decide (65536 < size) := by
    rw [branchTaken, value, kept 30 (by decide), sizeReg]
    rfl
  obtain ⟨b, e1, v1, m1⟩ := branchRow entry a 5 30 246 .BLTU r1 apc (target := 462) (by decide +kernel) (by decide)
  have bpc := congrArg CPU.pc v1
  change b.cpu.pc = start.place.code + BitVec.ofNat 64 (if branchTaken .BLTU (a.cpu.reg 5) (a.cpu.reg 30)
    then 462 else 220) at bpc
  rw [maxTest] at bpc
  have bRegs (r : Reg) (h : r ≠ 5) : b.cpu.reg r = before.cpu.reg r := by rw [v1]; exact kept r h
  by_cases large : 65536 < size
  · exact ⟨b, by simpa only [rawGateTrace, ite_eq_left large, List.append_nil] using Path.step e0 (Path.step e1 (.done _)),
      by simpa [large] using bpc, bRegs, m1.trans m0⟩
  · have ready : b.cpu.pc = start.place.code + 220#64 := by simpa [large] using bpc
    have quotaTest : branchTaken .BLTU (b.cpu.reg 31) (b.cpu.reg 30) = decide (quota < size) := by
      rw [branchTaken, bRegs 31 (by decide), bRegs 30 (by decide), quotaReg, sizeReg]
    obtain ⟨c, e2, v2, m2⟩ := branchRow entry b 31 30 254 .BLTU r2 ready
      (target := 474) (by decide +kernel) (by decide)
    have cpc := congrArg CPU.pc v2
    change c.cpu.pc = start.place.code + BitVec.ofNat 64 (if branchTaken .BLTU (b.cpu.reg 31) (b.cpu.reg 30)
      then 474 else 224) at cpc
    refine ⟨c, by rw [rawGateTrace, ite_eq_right large]; exact Path.step e0 (Path.step e1 (Path.step e2 (.done _))),
      ?_, fun r h => by rw [v2]; exact bRegs r h, m2.trans (m1.trans m0)⟩
    rw [quotaTest] at cpc
    by_cases lack : quota < size <;> simpa [large, lack] using cpc

end Snappy.FrameUncompress.RISCV64
