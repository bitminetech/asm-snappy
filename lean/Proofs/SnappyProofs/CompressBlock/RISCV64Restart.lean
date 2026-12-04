import SnappyProofs.CompressBlock.RISCV64ProbeAdvance

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.GetUncompressedLength.RISCV64 (retireMove)
open Snappy.ReadLength.RISCV64 (Event)

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

private def startSkip : Site := ⟨144, .base 0x02000693, .ITYPE (32, .Regidx 0, .Regidx 13, .ADDI)⟩
private def startNext : Site := ⟨148, .compressed 0x8766, .C_MV (.Regidx 14, .Regidx 25)⟩

def restartTrace (code : Addr) : List Event :=
  [Snappy.ReadLength.RISCV64.site code 144 4, Snappy.ReadLength.RISCV64.site code 148 2]

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl

/-- Reset the skip counter and start probing at the current position. -/
theorem restartProbe {start : Call} (entry : Entry image start) (a : Cursor start)
    (pc : a.cpu.pc = start.code + 144#64) :
    ∃ after : Cursor start, Path image start.code (restartTrace start.code) a.machine after.machine ∧
      after.cpu.pc = start.code + 150#64 ∧ after.cpu.reg 13 = 32#64 ∧
      after.cpu.reg 14 = a.cpu.reg 25 ∧
      (∀ r, r ≠ 13 → r ≠ 14 → after.cpu.reg r = a.cpu.reg r) ∧ after.memory = a.memory := by
  have setCounter : RegisterRetires a.machine 4 startSkip.instruction
      ((a.cpu.put 13 (a.cpu.reg 0 + (32 : BitVec 12).signExtend 64)).advance 4) := by
    apply retire_register_write _ _ a.registers
    exact run_ITYPE _ _ (a.registers.next (a.cpu.advance 4).pc) 13 0 32 .ADDI
  obtain ⟨b, p0, bCPU, bMem⟩ := a.regStep entry (site := startSkip) rfl pc setCounter
  have bPC : b.cpu.pc = start.code + 148#64 := by
    simp only [bCPU, CPU.advance, pc_put, pc, BitVec.add_assoc]
    rfl
  obtain ⟨after, p1, finalCPU, finalMem⟩ := b.regStep entry (site := startNext) rfl bPC (retireMove _ _ b.registers 14 25)
  have ev0 : observed a.cpu startSkip = Snappy.ReadLength.RISCV64.site start.code 144 4 := by
    simp only [observed, Snappy.ReadLength.RISCV64.site, pc]
    rfl
  have ev1 : observed b.cpu startNext = Snappy.ReadLength.RISCV64.site start.code 148 2 := by
    simp only [observed, Snappy.ReadLength.RISCV64.site, bPC]
    rfl
  refine ⟨after, .next (ev0 ▸ p0) (.next (ev1 ▸ p1) (.done _)), ?_, ?_, ?_, ?_, finalMem.trans bMem⟩
  · simp only [finalCPU, CPU.advance, pc_put, bPC, BitVec.add_assoc]
    rfl
  · simpa [finalCPU, bCPU, reg_put] using (reg_zero a.cpu)
  · simp [finalCPU, bCPU, reg_put]
  · intro r other13 other14
    by_cases zero : r = (0 : Reg)
    · subst r; rw [reg_zero, reg_zero]
    · simp only [finalCPU, bCPU, reg_advance, reg_put, ite_eq_right zero, ite_eq_right other13,
        ite_eq_right other14]

end Snappy.CompressBlock.RISCV64
