import SnappyProofs.CompressBlock.RISCV64Setup
import SnappyProofs.CompressBlock.SearchSchedule
import SnappyProofs.CompressBlock.RISCV64Trace

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.GetUncompressedLength.RISCV64 (retireMove retireAdd)
open Snappy.ReadLength.RISCV64 (Event pcEven_offset)

set_option maxRecDepth 65536
set_option maxHeartbeats 13000000

private def copyPosition : Site := ⟨150, .compressed 0x8cba, .C_MV (.Regidx 25, .Regidx 14)⟩
private def skipDistance : Site := ⟨152, .base 0x0056d393, .SHIFTIOP (5, .Regidx 13, .Regidx 7, .SRLI)⟩
private def nextPosition : Site := ⟨156, .base 0x007c8733, .RTYPE (.Regidx 7, .Regidx 25, .Regidx 14, .ADD)⟩
private def raiseSkip : Site := ⟨160, .compressed 0x969e, .C_ADD (.Regidx 13, .Regidx 7)⟩
private def checkLimit : Site := ⟨162, .base 0x28ebe563, .BTYPE (650, .Regidx 14, .Regidx 23, .BLTU)⟩

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl
@[simp] private theorem reg_changePC (s : CPU) (pc : Addr) (r : Reg) :
    ({s with pc} : CPU).reg r = s.reg r := rfl

def AdvanceUntouched (r : Reg) : Prop := r ≠ 7 ∧ r ≠ 13 ∧ r ≠ 14 ∧ r ≠ 25

private def advanceRows : List (Nat × Nat) := [(150, 2), (152, 4), (156, 4), (160, 2), (162, 4)]

def advanceTrace (code : Addr) : List Event :=
  advanceRows.map (fun (offset, width) => Snappy.ReadLength.RISCV64.site code offset width)

theorem ownsAdvance (start : Call) (past : List Event) :
    Snappy.UncompressBlock.RISCV64.OwnsEvents (fun a => Borrowed start a 1) past (advanceTrace start.code) :=
  ownsInstructions start.code advanceRows _ past

structure ProbeAdvanced (start : Call) (before after : Cursor start) (position skip : Nat) (trace : List Event) : Prop where
  ran : Path image start.code trace before.machine after.machine
  steps : trace.length = 5
  pc : after.cpu.pc = start.code +
    (if start.input.length - 15 < position + skip / 32 then 812#64 else 166#64)
  current : after.cpu.reg 25 = BitVec.ofNat 64 position
  next : after.cpu.reg 14 = BitVec.ofNat 64 (position + skip / 32)
  increased : after.cpu.reg 13 = BitVec.ofNat 64 (skip + skip / 32)
  preserved : ∀ r, AdvanceUntouched r → after.cpu.reg r = before.cpu.reg r
  memory : after.memory = before.memory

private theorem divisionShift (count : Nat) (fits : count < 2 ^ 64) :
    BitVec.ofNat 64 count >>> 5 = BitVec.ofNat 64 (count / 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- Execute the skip arithmetic and the stop-at-margin check at the
head of the actual linked search loop. -/
theorem advanceProbe {start : Call} (entry : Entry image start) (a : Cursor start)
    (position skip : Nat) (schedule : SearchCursor position skip) (inside : position ≤ start.input.length)
    (pc : a.cpu.pc = start.code + 150#64)
    (positionReg : a.cpu.reg 14 = BitVec.ofNat 64 position)
    (skipReg : a.cpu.reg 13 = BitVec.ofNat 64 skip)
    (margin : a.cpu.reg 23 = BitVec.ofNat 64 (start.input.length - 15)) :
    ∃ after : Cursor start, ProbeAdvanced start a after position skip (advanceTrace start.code) := by
  have ⟨positionFits, skipFits⟩ := schedule.retirement_fits inside entry.count
  obtain ⟨b, p0, bCPU, bMem⟩ := a.regStep entry (site := copyPosition) rfl pc (retireMove _ _ a.registers 25 14)
  have bPC : b.cpu.pc = start.code + 152#64 := by simp only [bCPU, CPU.advance, pc_put, pc, BitVec.add_assoc]; rfl
  have divide : RegisterRetires b.machine 4 skipDistance.instruction
      ((b.cpu.put 7 (b.cpu.reg 13 >>> 5)).advance 4) := by
    apply retire_register_write _ _ b.registers
    exact run_SHIFTIOP _ _ (b.registers.next (b.cpu.advance 4).pc) 7 13 5 .SRLI
  obtain ⟨c, p1, cCPU, cMem⟩ := b.regStep entry (site := skipDistance) rfl bPC divide
  have cPC : c.cpu.pc = start.code + 156#64 := by simp only [cCPU, CPU.advance, pc_put, bPC, BitVec.add_assoc]; rfl
  have advance : RegisterRetires c.machine 4 nextPosition.instruction
      ((c.cpu.put 14 (c.cpu.reg 25 + c.cpu.reg 7)).advance 4) := by
    apply retire_register_write _ _ c.registers
    exact run_RTYPE _ _ (c.registers.next (c.cpu.advance 4).pc) 14 25 7 .ADD
  obtain ⟨d, p2, dCPU, dMem⟩ := c.regStep entry (site := nextPosition) rfl cPC advance
  have dPC : d.cpu.pc = start.code + 160#64 := by simp only [dCPU, CPU.advance, pc_put, cPC, BitVec.add_assoc]; rfl
  obtain ⟨e, p3, eCPU, eMem⟩ := d.regStep entry (site := raiseSkip) rfl dPC (retireAdd _ _ d.registers 13 7)
  have ePC : e.cpu.pc = start.code + 162#64 := by simp only [eCPU, CPU.advance, pc_put, dPC, BitVec.add_assoc]; rfl
  have current : e.cpu.reg 25 = BitVec.ofNat 64 position := by
    simpa [eCPU, dCPU, cCPU, bCPU, reg_put] using positionReg
  have next : e.cpu.reg 14 = BitVec.ofNat 64 (position + skip / 32) := by
    have origin : a.cpu.reg 14#5 = BitVec.ofNat 64 position := positionReg
    have prior : a.cpu.reg 13#5 = BitVec.ofNat 64 skip := skipReg
    have shift := divisionShift skip (by omega)
    simp [eCPU, dCPU, cCPU, bCPU, reg_put, origin, prior, shift, BitVec.ofNat_add_ofNat]
  have grown : e.cpu.reg 13 = BitVec.ofNat 64 (skip + skip / 32) := by
    have prior : a.cpu.reg 13#5 = BitVec.ofNat 64 skip := skipReg
    have shift := divisionShift skip (by omega)
    simp [eCPU, dCPU, cCPU, bCPU, reg_put, prior, shift, BitVec.ofNat_add_ofNat]
  have guard : e.cpu.reg 23 = BitVec.ofNat 64 (start.input.length - 15) := by
    simpa [eCPU, dCPU, cCPU, bCPU, reg_put] using margin
  have exit : e.cpu.pc + (650 : BitVec 13).signExtend 64 = start.code + 812#64 := by
    rw [ePC]
    change start.code + 162#64 + 650#64 = _
    bv_omega
  have aligned : Sail.BitVec.access (e.cpu.pc + (650 : BitVec 13).signExtend 64) 0 = 0#1 := by
    have even : start.code.toNat % 2 = 0 := by have h := entry.codeAlign; omega
    rw [exit]
    apply pcEven_offset even
    decide
  obtain ⟨after, p4, finalCPU, finalMem⟩ := e.branch entry (site := checkLimit) rfl ePC 23 14 650 .BLTU
    ⟨rfl, rfl⟩ aligned
  have stopped : branchTaken .BLTU (e.cpu.reg 23) (e.cpu.reg 14) =
      decide (start.input.length - 15 < position + skip / 32) := by
    have n := entry.count
    rw [branchTaken, guard, next]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt positionFits,
      Nat.mod_eq_of_lt (by omega : start.input.length - 15 < 2 ^ 64)]
  have ev0 : observed a.cpu copyPosition = Snappy.ReadLength.RISCV64.site start.code 150 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc]
    rfl
  have ev1 : observed b.cpu skipDistance = Snappy.ReadLength.RISCV64.site start.code 152 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [bPC]
    rfl
  have ev2 : observed c.cpu nextPosition = Snappy.ReadLength.RISCV64.site start.code 156 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [cPC]
    rfl
  have ev3 : observed d.cpu raiseSkip = Snappy.ReadLength.RISCV64.site start.code 160 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [dPC]
    rfl
  have ev4 : observed e.cpu checkLimit = Snappy.ReadLength.RISCV64.site start.code 162 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [ePC]
    rfl
  have ran : Path image start.code (advanceTrace start.code) a.machine after.machine := by
    change Path image start.code
      [Snappy.ReadLength.RISCV64.site start.code 150 2, Snappy.ReadLength.RISCV64.site start.code 152 4,
       Snappy.ReadLength.RISCV64.site start.code 156 4, Snappy.ReadLength.RISCV64.site start.code 160 2,
       Snappy.ReadLength.RISCV64.site start.code 162 4] _ _
    exact .next (ev0 ▸ p0) (.next (ev1 ▸ p1) (.next (ev2 ▸ p2) (.next (ev3 ▸ p3) (.next (ev4 ▸ p4) (.done _)))))
  refine ⟨after, ⟨ran, rfl, ?_, ?_, ?_, ?_, ?_,
    finalMem.trans (eMem.trans (dMem.trans (cMem.trans bMem)))⟩⟩
  · rw [finalCPU, stopped, exit]
    have continues : (e.cpu.advance 4).pc = start.code + 166#64 := by
      simp only [CPU.advance, ePC, BitVec.add_assoc]
      rfl
    rw [continues]
    by_cases finished : start.input.length - 15 < position + skip / 32 <;> simp [finished]
  · rw [finalCPU]; exact current
  · rw [finalCPU]; exact next
  · rw [finalCPU]; exact grown
  · intro r keep
    obtain ⟨p7, p13, p14, p25⟩ := keep
    by_cases zero : r = (0 : Reg)
    · subst r; rw [reg_zero, reg_zero]
    · simp only [finalCPU, reg_changePC, eCPU, dCPU, cCPU, bCPU, reg_advance, reg_put, ite_eq_right zero,
        ite_eq_right p7, ite_eq_right p13, ite_eq_right p14, ite_eq_right p25]

end Snappy.CompressBlock.RISCV64
