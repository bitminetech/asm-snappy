import SnappyProofs.FrameUncompress.RISCV64RawIteration
import SnappyProofs.GetUncompressedLength.RISCV64Transfers

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event site)
open Snappy.GetUncompressedLength.RISCV64 (retireAdd)

def advanceEvents (p : Placement) : List Event :=
  [site p.code 422 2, site p.code 424 2, site p.code 426 2]

theorem advanceChunk {start : Invocation} (entry : Entry start) (before : Cursor start)
    (pc : before.cpu.pc = start.place.code + 422#64) :
    ∃ after : Cursor start, Path start.place.code (advanceEvents start.place) before.machine after.machine ∧
      after.cpu.pc = start.place.code + 62#64 ∧
      after.cpu.reg 22 = before.cpu.reg 22 + before.cpu.reg 24 + 4#64 ∧
      (∀ r : Reg, r ≠ 22 → after.cpu.reg r = before.cpu.reg r) ∧
      after.memory = before.memory := by
  let r0 : AtRow 422 2 (.C_ADD (.Regidx 22, .Regidx 24)) := ⟨rfl, rfl, rfl, rfl⟩
  let r1 : AtRow 424 2 (.C_ADDI (4, .Regidx 22)) := ⟨rfl, rfl, rfl, rfl⟩
  let r2 : AtRow 426 2 (.C_J (-182)) := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨a, e0, v0, m0⟩ := registerRow entry before r0 pc
    (retireAdd before.machine before.cpu before.registers 22 24) rfl
  have apc : a.cpu.pc = start.place.code + 424#64 := advancedPC (offset := 422) (width := 2) pc (by rw [v0]; rfl)
  obtain ⟨b, e1, v1, m1⟩ := compressedAddRow entry a 22 4 r1 apc
  have bpc : b.cpu.pc = start.place.code + 426#64 := advancedPC (offset := 424) (width := 2) apc (by rw [v1]; rfl)
  obtain ⟨c, e2, v2, m2⟩ := jumpRow entry b (-182) r2 bpc (target := 62) (by decide +kernel) (by decide)
  refine ⟨c, Path.step e0 (Path.step e1 (Path.step e2 (.done _))), congrArg CPU.pc v2, ?_, ?_, m2.trans (m1.trans m0)⟩
  · have cReg : c.cpu.reg 22 = b.cpu.reg 22 := by rw [v2]; rfl
    have bReg : b.cpu.reg 22 = a.cpu.reg 22 + 4#64 := by rw [v1]; rfl
    have aReg : a.cpu.reg 22 = before.cpu.reg 22 + before.cpu.reg 24 := by rw [v0]; rfl
    rw [cReg, bReg, aReg]
  · intro r h
    have cReg : c.cpu.reg r = b.cpu.reg r := by rw [v2]; rfl
    rw [cReg]
    have keep (cpu : CPU) (n : Addr) : ((cpu.put 22 n).advance 2).reg r = cpu.reg r := by
      change (cpu.put 22 n).reg r = _
      rw [reg_put, ite_eq_right h]
      split
      · rename_i zero
        subst r
        exact (reg_zero cpu).symm
      · rfl
    rw [v1, keep, v0, keep]

end Snappy.FrameUncompress.RISCV64
