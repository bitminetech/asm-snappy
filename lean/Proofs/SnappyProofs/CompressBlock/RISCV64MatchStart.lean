import SnappyProofs.CompressBlock.RISCV64Control

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.GetUncompressedLength.RISCV64 (retireMove)
open Snappy.ReadLength.RISCV64 (Event)

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private def savePosition : Site := ⟨404, .compressed 0x8866, .C_MV (.Regidx 16, .Regidx 25)⟩
private def passActive : Site := ⟨406, .compressed 0x0c91, .C_ADDI (4, .Regidx 25)⟩
private def passCandidate : Site := ⟨408, .base 0x00478f13, .ITYPE (4, .Regidx 15, .Regidx 30, .ADDI)⟩
private theorem saveRow : siteAt savePosition.offset = some savePosition := rfl
private theorem activeRow : siteAt passActive.offset = some passActive := rfl
private theorem candidateRow : siteAt passCandidate.offset = some passCandidate := rfl

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl

def matchStartTrace (code : Addr) : List Event :=
  [Snappy.ReadLength.RISCV64.site code 404 2, Snappy.ReadLength.RISCV64.site code 406 2,
   Snappy.ReadLength.RISCV64.site code 408 4]

/-- Move both match-extension indices past the four compared bytes. -/
theorem startMatch {start : Call} (entry : Entry image start) (a : Cursor start)
    (pc : a.cpu.pc = start.code + 404#64) :
    ∃ after : Cursor start, Path image start.code (matchStartTrace start.code) a.machine after.machine ∧
      after.cpu.pc = start.code + 412#64 ∧ after.cpu.reg 16 = a.cpu.reg 25 ∧
      after.cpu.reg 25 = a.cpu.reg 25 + 4#64 ∧ after.cpu.reg 30 = a.cpu.reg 15 + 4#64 ∧
      (∀ r, r ≠ 16 → r ≠ 25 → r ≠ 30 → after.cpu.reg r = a.cpu.reg r) ∧
      after.memory = a.memory := by
  obtain ⟨b, p0, bCPU, bMem⟩ := a.regStep entry saveRow pc (retireMove _ _ a.registers 16 25)
  have bPC : b.cpu.pc = start.code + 406#64 := by
    simp only [bCPU, CPU.advance, pc_put, pc, BitVec.add_assoc]
    rfl
  obtain ⟨c, p1, cCPU, cMem⟩ := b.regStep entry activeRow bPC (retire_C_ADDI_exact _ _ b.registers 25 4)
  have cPC : c.cpu.pc = start.code + 408#64 := by
    simp only [cCPU, CPU.advance, pc_put, bPC, BitVec.add_assoc]
    rfl
  have advance : RegisterRetires c.machine 4 passCandidate.instruction
      ((c.cpu.put 30 (c.cpu.reg 15 + (4 : BitVec 12).signExtend 64)).advance 4) := by
    apply retire_register_write _ _ c.registers
    exact run_ITYPE _ _ (c.registers.next (c.cpu.advance 4).pc) 30 15 4 .ADDI
  obtain ⟨after, p2, finalCPU, finalMem⟩ := c.regStep entry candidateRow cPC advance
  have ev0 : observed a.cpu savePosition = Snappy.ReadLength.RISCV64.site start.code 404 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc]
    rfl
  have ev1 : observed b.cpu passActive = Snappy.ReadLength.RISCV64.site start.code 406 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [bPC]
    rfl
  have ev2 : observed c.cpu passCandidate = Snappy.ReadLength.RISCV64.site start.code 408 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [cPC]
    rfl
  refine ⟨after, .next (ev0 ▸ p0) (.next (ev1 ▸ p1) (.next (ev2 ▸ p2) (.done _))), ?_, ?_, ?_, ?_, ?_,
    finalMem.trans (cMem.trans bMem)⟩
  · simp only [finalCPU, CPU.advance, pc_put, cPC, BitVec.add_assoc]
    rfl
  · simp [finalCPU, cCPU, bCPU, reg_put]
  · simp [finalCPU, cCPU, bCPU, reg_put]
  · simp [finalCPU, cCPU, bCPU, reg_put]
  · intro r p16 p25 p30
    by_cases zero : r = (0 : Reg)
    · subst r; rw [reg_zero, reg_zero]
    · simp only [finalCPU, cCPU, bCPU, reg_advance, reg_put, ite_eq_right zero, ite_eq_right p16,
        ite_eq_right p25, ite_eq_right p30]

private def copyDistance : Site := ⟨442, .base 0x40f80e33, .RTYPE (.Regidx 15, .Regidx 16, .Regidx 28, .SUB)⟩
private def matchLength : Site := ⟨446, .base 0x410c8eb3, .RTYPE (.Regidx 16, .Regidx 25, .Regidx 29, .SUB)⟩
private theorem distanceRow : siteAt copyDistance.offset = some copyDistance := rfl
private theorem lengthRow : siteAt matchLength.offset = some matchLength := rfl

def matchFinishTrace (code : Addr) : List Event :=
  [Snappy.ReadLength.RISCV64.site code 442 4, Snappy.ReadLength.RISCV64.site code 446 4]

/-- Calculate the copy distance and matched length after extension stops. -/
theorem finishMatch {start : Call} (entry : Entry image start) (a : Cursor start)
    (pc : a.cpu.pc = start.code + 442#64) :
    ∃ after : Cursor start, Path image start.code (matchFinishTrace start.code) a.machine after.machine ∧
      after.cpu.pc = start.code + 450#64 ∧ after.cpu.reg 28 = a.cpu.reg 16 - a.cpu.reg 15 ∧
      after.cpu.reg 29 = a.cpu.reg 25 - a.cpu.reg 16 ∧
      (∀ r, r ≠ 28 → r ≠ 29 → after.cpu.reg r = a.cpu.reg r) ∧ after.memory = a.memory := by
  have distance : RegisterRetires a.machine 4 copyDistance.instruction
      ((a.cpu.put 28 (a.cpu.reg 16 - a.cpu.reg 15)).advance 4) := by
    apply retire_register_write _ _ a.registers
    exact run_RTYPE _ _ (a.registers.next (a.cpu.advance 4).pc) 28 16 15 .SUB
  obtain ⟨b, p0, bCPU, bMem⟩ := a.regStep entry distanceRow pc distance
  have bPC : b.cpu.pc = start.code + 446#64 := by
    simp only [bCPU, CPU.advance, pc_put, pc, BitVec.add_assoc]
    rfl
  have length : RegisterRetires b.machine 4 matchLength.instruction
      ((b.cpu.put 29 (b.cpu.reg 25 - b.cpu.reg 16)).advance 4) := by
    apply retire_register_write _ _ b.registers
    exact run_RTYPE _ _ (b.registers.next (b.cpu.advance 4).pc) 29 25 16 .SUB
  obtain ⟨after, p1, finalCPU, finalMem⟩ := b.regStep entry lengthRow bPC length
  have ev0 : observed a.cpu copyDistance = Snappy.ReadLength.RISCV64.site start.code 442 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc]
    rfl
  have ev1 : observed b.cpu matchLength = Snappy.ReadLength.RISCV64.site start.code 446 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [bPC]
    rfl
  refine ⟨after, .next (ev0 ▸ p0) (.next (ev1 ▸ p1) (.done _)), ?_, ?_, ?_, ?_, finalMem.trans bMem⟩
  · simp only [finalCPU, CPU.advance, pc_put, bPC, BitVec.add_assoc]
    rfl
  · simp [finalCPU, bCPU, reg_put]
  · simp [finalCPU, bCPU, reg_put]
  · intro r p28 p29
    by_cases zero : r = (0 : Reg)
    · subst r; rw [reg_zero, reg_zero]
    · simp only [finalCPU, bCPU, reg_advance, reg_put, ite_eq_right zero, ite_eq_right p28, ite_eq_right p29]

end Snappy.CompressBlock.RISCV64
