import SnappyProofs.CompressBlock.RISCV64Setup
import SnappyProofs.CompressBlock.RISCV64Trace

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event pcEven_offset)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 14000000

private def loadSmallLength : Site := ⟨520, .compressed 0x42b1, .C_LI (12, .Regidx 5)⟩
private def shortMatch : Site := ⟨522, .base 0x025ef663, .BTYPE (44, .Regidx 5, .Regidx 29, .BGEU)⟩
private def loadDistanceSeed : Site := ⟨526, .compressed 0x4285, .C_LI (1, .Regidx 5)⟩
private def shiftDistanceSeed : Site := ⟨528, .compressed 0x02ae, .C_SLLI (11, .Regidx 5)⟩
private def nearMatch : Site := ⟨530, .base 0x025e7263, .BTYPE (36, .Regidx 5, .Regidx 28, .BGEU)⟩
private theorem loadSmallLengthRow : siteAt loadSmallLength.offset = some loadSmallLength := rfl
private theorem shortMatchRow : siteAt shortMatch.offset = some shortMatch := rfl
private theorem loadDistanceSeedRow : siteAt loadDistanceSeed.offset = some loadDistanceSeed := rfl
private theorem shiftDistanceSeedRow : siteAt shiftDistanceSeed.offset = some shiftDistanceSeed := rfl
private theorem nearMatchRow : siteAt nearMatch.offset = some nearMatch := rfl

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl
@[simp] private theorem reg_changePC (s : CPU) (pc : Addr) (r : Reg) :
    ({s with pc} : CPU).reg r = s.reg r := rfl

private def lengthRows : List (Nat × Nat) := [(520, 2), (522, 4)]
private def distanceRows : List (Nat × Nat) := [(526, 2), (528, 2), (530, 4)]

private def controlTrace (code : Addr) (rows : List (Nat × Nat)) : List Event :=
  rows.map (fun (off, width) => Snappy.ReadLength.RISCV64.site code off width)

def finalChoiceTrace (code : Addr) (length : Nat) : List Event :=
  controlTrace code lengthRows ++ (if length < 12 then controlTrace code distanceRows else [])

theorem ownsFinalChoice (start : Call) (length : Nat) (past : List Event) :
    OwnsEvents (fun a => Borrowed start a 1) past (finalChoiceTrace start.code length) := by
  unfold finalChoiceTrace
  apply OwnsEvents.append (ownsInstructions start.code lengthRows _ past)
  by_cases short : length < 12
  · rw [ite_eq_left short]
    exact ownsInstructions start.code distanceRows _ _
  · rw [ite_eq_right short]
    trivial

private theorem selectLength {start : Call} (entry : Entry image start) (a : Cursor start)
    (length : Nat) (fits : length ≤ 64) (pc : a.cpu.pc = start.code + 520#64)
    (count : a.cpu.reg 29 = BitVec.ofNat 64 length) :
    ∃ after : Cursor start, Path image start.code (controlTrace start.code lengthRows) a.machine after.machine ∧
      after.cpu.pc = start.code + (if length < 12 then 526#64 else 566#64) ∧
      (∀ r, r ≠ 5 → after.cpu.reg r = a.cpu.reg r) ∧ after.memory = a.memory := by
  obtain ⟨b, p0, bCPU, bMem⟩ := a.regStep entry loadSmallLengthRow pc (retire_C_LI _ _ a.registers 5 12)
  have bPC : b.cpu.pc = start.code + 522#64 := by
    simp only [bCPU, CPU.advance, pc_put, pc, BitVec.add_assoc]
    rfl
  have target : b.cpu.pc + (44 : BitVec 13).signExtend 64 = start.code + 566#64 := by
    rw [bPC]
    change start.code + 522#64 + 44#64 = _
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (b.cpu.pc + (44 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [target]
    have even : start.code.toNat % 2 = 0 := by have h := entry.codeAlign; omega
    exact pcEven_offset even (by decide)
  obtain ⟨after, p1, finalCPU, finalMem⟩ := b.branch entry shortMatchRow bPC 29 5 44 .BGEU ⟨rfl, rfl⟩ aligned
  have available : b.cpu.reg 29 = BitVec.ofNat 64 length := by simpa [bCPU, reg_put] using count
  have threshold : b.cpu.reg 5 = 12#64 := by simp [bCPU, reg_put]
  have taken : branchTaken .BGEU (b.cpu.reg 29) (b.cpu.reg 5) = decide (12 ≤ length) := by
    have number : (b.cpu.reg 29).toNat = length := by
      rw [available, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [branchTaken, number, threshold]
    rfl
  have e0 : observed a.cpu loadSmallLength = Snappy.ReadLength.RISCV64.site start.code 520 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc]; rfl
  have e1 : observed b.cpu shortMatch = Snappy.ReadLength.RISCV64.site start.code 522 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [bPC]; rfl
  have ran : Path image start.code (controlTrace start.code lengthRows) a.machine after.machine := by
    change Path image start.code
      [Snappy.ReadLength.RISCV64.site start.code 520 2, Snappy.ReadLength.RISCV64.site start.code 522 4] _ _
    exact .next (e0 ▸ p0) (.next (e1 ▸ p1) (.done _))
  refine ⟨after, ran, ?_, ?_, finalMem.trans bMem⟩
  · have falls : (b.cpu.advance 4).pc = start.code + 526#64 := by
      simp only [CPU.advance, bPC, BitVec.add_assoc]
      rfl
    rw [finalCPU, taken, target, falls]
    by_cases small : length < 12
    · simp [small, show ¬12 ≤ length by omega]
    · simp [small, show 12 ≤ length by omega]
  · intro r p5
    have held : after.cpu.reg r = b.cpu.reg r :=
      (congrArg (fun s : CPU => s.reg r) finalCPU).trans (reg_changePC _ _ _)
    rw [held]
    by_cases zero : r = 0
    · subst r; rw [reg_zero, reg_zero]
    · simp only [bCPU, reg_advance, reg_put, ite_eq_right zero, ite_eq_right p5]

private theorem selectDistance {start : Call} (entry : Entry image start) (a : Cursor start)
    (distance : Nat) (fits : distance < 65536) (pc : a.cpu.pc = start.code + 526#64)
    (offset : a.cpu.reg 28 = BitVec.ofNat 64 distance) :
    ∃ after : Cursor start, Path image start.code (controlTrace start.code distanceRows) a.machine after.machine ∧
      after.cpu.pc = start.code + (if distance < 2048 then 534#64 else 566#64) ∧
      (∀ r, r ≠ 5 → after.cpu.reg r = a.cpu.reg r) ∧ after.memory = a.memory := by
  obtain ⟨b, p0, bCPU, bMem⟩ := a.regStep entry loadDistanceSeedRow pc (retire_C_LI _ _ a.registers 5 1)
  have bPC : b.cpu.pc = start.code + 528#64 := by
    simp only [bCPU, CPU.advance, pc_put, pc, BitVec.add_assoc]
    rfl
  obtain ⟨c, p1, cCPU, cMem⟩ := b.regStep entry shiftDistanceSeedRow bPC (retire_C_SLLI_exact _ _ b.registers 5 11)
  have cPC : c.cpu.pc = start.code + 530#64 := by
    simp only [cCPU, CPU.advance, pc_put, bPC, BitVec.add_assoc]
    rfl
  have target : c.cpu.pc + (36 : BitVec 13).signExtend 64 = start.code + 566#64 := by
    rw [cPC]
    change start.code + 530#64 + 36#64 = _
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (c.cpu.pc + (36 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [target]
    have even : start.code.toNat % 2 = 0 := by have h := entry.codeAlign; omega
    exact pcEven_offset even (by decide)
  obtain ⟨after, p2, finalCPU, finalMem⟩ := c.branch entry nearMatchRow cPC 28 5 36 .BGEU ⟨rfl, rfl⟩ aligned
  have available : c.cpu.reg 28 = BitVec.ofNat 64 distance := by simpa [cCPU, bCPU, reg_put] using offset
  have threshold : c.cpu.reg 5 = 2048#64 := by simp [cCPU, bCPU, reg_put]
  have taken : branchTaken .BGEU (c.cpu.reg 28) (c.cpu.reg 5) = decide (2048 ≤ distance) := by
    have number : (c.cpu.reg 28).toNat = distance := by
      rw [available, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [branchTaken, number, threshold]
    rfl
  have e0 : observed a.cpu loadDistanceSeed = Snappy.ReadLength.RISCV64.site start.code 526 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc]; rfl
  have e1 : observed b.cpu shiftDistanceSeed = Snappy.ReadLength.RISCV64.site start.code 528 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [bPC]; rfl
  have e2 : observed c.cpu nearMatch = Snappy.ReadLength.RISCV64.site start.code 530 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [cPC]; rfl
  have ran : Path image start.code (controlTrace start.code distanceRows) a.machine after.machine := by
    change Path image start.code [Snappy.ReadLength.RISCV64.site start.code 526 2,
      Snappy.ReadLength.RISCV64.site start.code 528 2, Snappy.ReadLength.RISCV64.site start.code 530 4] _ _
    exact .next (e0 ▸ p0) (.next (e1 ▸ p1) (.next (e2 ▸ p2) (.done _)))
  refine ⟨after, ran, ?_, ?_, finalMem.trans (cMem.trans bMem)⟩
  · have falls : (c.cpu.advance 4).pc = start.code + 534#64 := by
      simp only [CPU.advance, cPC, BitVec.add_assoc]
      rfl
    rw [finalCPU, taken, target, falls]
    by_cases small : distance < 2048
    · simp [small, show ¬2048 ≤ distance by omega]
    · simp [small, show 2048 ≤ distance by omega]
  · intro r p5
    have held : after.cpu.reg r = c.cpu.reg r :=
      (congrArg (fun s : CPU => s.reg r) finalCPU).trans (reg_changePC _ _ _)
    rw [held]
    by_cases zero : r = 0
    · subst r; rw [reg_zero, reg_zero]
    · simp only [cCPU, bCPU, reg_advance, reg_put, ite_eq_right zero, ite_eq_right p5]

/-- The final copy uses Type 1 exactly when its length and distance fit
the native branch thresholds. -/
theorem selectFinalCopy {start : Call} (entry : Entry image start) (a : Cursor start)
    (length distance : Nat) (lenFits : length ≤ 64) (offFits : distance < 65536)
    (pc : a.cpu.pc = start.code + 520#64) (count : a.cpu.reg 29 = BitVec.ofNat 64 length)
    (offset : a.cpu.reg 28 = BitVec.ofNat 64 distance) :
    ∃ after : Cursor start, Path image start.code (finalChoiceTrace start.code length) a.machine after.machine ∧
      after.cpu.pc = start.code + (if length < 12 ∧ distance < 2048 then 534#64 else 566#64) ∧
      (∀ r, r ≠ 5 → after.cpu.reg r = a.cpu.reg r) ∧ after.memory = a.memory := by
  obtain ⟨b, first, bPC, bKept, bMem⟩ := selectLength entry a length lenFits pc count
  by_cases short : length < 12
  · obtain ⟨after, tail, finalPC, kept, finalMem⟩ := selectDistance entry b distance offFits
      (by simpa [short] using bPC) ((bKept 28 (by decide)).trans offset)
    refine ⟨after, ?_, ?_, fun r p5 => (kept r p5).trans (bKept r p5), finalMem.trans bMem⟩
    · simpa only [finalChoiceTrace, ite_eq_left short] using Path.append first tail
    · simpa [short] using finalPC
  · exact ⟨b, by simpa [finalChoiceTrace, short] using first, by simpa [short] using bPC, bKept, bMem⟩

end Snappy.CompressBlock.RISCV64
