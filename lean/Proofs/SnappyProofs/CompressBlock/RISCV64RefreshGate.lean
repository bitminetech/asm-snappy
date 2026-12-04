import SnappyProofs.CompressBlock.RISCV64Search

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.GetUncompressedLength.RISCV64 (retireMove)
open Snappy.ReadLength.RISCV64 (Event pcEven_offset)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private def setPending : Site := ⟨594, .compressed 0x8c66, .C_MV (.Regidx 24, .Regidx 25)⟩
private def testMargin : Site := ⟨596, .base 0x0d7cfc63, .BTYPE (216, .Regidx 23, .Regidx 25, .BGEU)⟩
private theorem pendingRow : siteAt setPending.offset = some setPending := rfl
private theorem marginRow : siteAt testMargin.offset = some testMargin := rfl

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl
@[simp] private theorem reg_changePC (s : CPU) (pc : Addr) (r : Reg) :
    ({s with pc} : CPU).reg r = s.reg r := rfl

def refreshGateTrace (code : Addr) : List Event :=
  [Snappy.ReadLength.RISCV64.site code 594 2, Snappy.ReadLength.RISCV64.site code 596 4]

theorem ownsRefreshGate (start : Call) (past : List Event) :
    OwnsEvents (fun a => Borrowed start a 1) past (refreshGateTrace start.code) :=
  ownsInstructions start.code [(594, 2), (596, 4)] _ past

/-- Record the match end as the pending literal start, then decide
whether refreshing the table can still read two complete windows. -/
theorem refreshGate {start : Call} (entry : Entry image start) (a : Cursor start)
    (position : Nat) (inside : position ≤ start.input.length) (pc : a.cpu.pc = start.code + 594#64)
    (next : a.cpu.reg 25 = BitVec.ofNat 64 position)
    (guard : a.cpu.reg 23 = BitVec.ofNat 64 (start.input.length - 15)) :
    ∃ after : Cursor start, Path image start.code (refreshGateTrace start.code) a.machine after.machine ∧
      after.cpu.pc = start.code + (if position < start.input.length - 15 then 600#64 else 812#64) ∧
      after.cpu.reg 24 = BitVec.ofNat 64 position ∧
      (∀ r, r ≠ 24 → after.cpu.reg r = a.cpu.reg r) ∧ after.memory = a.memory := by
  obtain ⟨b, first, bCPU, bMem⟩ := a.regStep entry pendingRow pc (retireMove _ _ a.registers 24 25)
  have bPC : b.cpu.pc = start.code + 596#64 := by
    simp only [bCPU, CPU.advance, pc_put, pc, BitVec.add_assoc]
    rfl
  have target : b.cpu.pc + (216 : BitVec 13).signExtend 64 = start.code + 812#64 := by
    rw [bPC]
    change start.code + 596#64 + 216#64 = _
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (b.cpu.pc + (216 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [target]
    have even : start.code.toNat % 2 = 0 := by have h := entry.codeAlign; omega
    exact pcEven_offset even (by decide)
  obtain ⟨after, second, finalCPU, finalMem⟩ := b.branch entry marginRow bPC 25 23 216 .BGEU ⟨rfl, rfl⟩ aligned
  have bPos : b.cpu.reg 25 = BitVec.ofNat 64 position := by simpa [bCPU, reg_put] using next
  have bGuard : b.cpu.reg 23 = BitVec.ofNat 64 (start.input.length - 15) := by simpa [bCPU, reg_put] using guard
  have limit := entry.count
  have taken : branchTaken .BGEU (b.cpu.reg 25) (b.cpu.reg 23) =
      decide (start.input.length - 15 ≤ position) := by
    rw [branchTaken, bPos, bGuard]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : position < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : start.input.length - 15 < 2 ^ 64)]
  have e0 : observed a.cpu setPending = Snappy.ReadLength.RISCV64.site start.code 594 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc]; rfl
  have e1 : observed b.cpu testMargin = Snappy.ReadLength.RISCV64.site start.code 596 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [bPC]; rfl
  have same (r : Reg) : after.cpu.reg r = b.cpu.reg r :=
    (congrArg (fun s : CPU => s.reg r) finalCPU).trans (reg_changePC _ _ _)
  refine ⟨after, .next (e0 ▸ first) (.next (e1 ▸ second) (.done _)), ?_, ?_, ?_, finalMem.trans bMem⟩
  · have falls : (b.cpu.advance 4).pc = start.code + 600#64 := by
      simp only [CPU.advance, bPC, BitVec.add_assoc]
      rfl
    rw [finalCPU, target, falls, taken]
    by_cases more : position < start.input.length - 15
    · simp [more, show ¬start.input.length - 15 ≤ position by omega]
    · simp [more, show start.input.length - 15 ≤ position by omega]
  · rw [same]
    simpa [bCPU, reg_put] using next
  · intro r p24
    rw [same]
    by_cases zero : r = 0
    · subst r; rw [reg_zero, reg_zero]
    · simp only [bCPU, reg_advance, reg_put, ite_eq_right zero, ite_eq_right p24]

private def tailEnd : Site := ⟨812, .compressed 0x8cca, .C_MV (.Regidx 25, .Regidx 18)⟩
private def tailTest : Site := ⟨814, .base 0x0d2c7963, .BTYPE (210, .Regidx 18, .Regidx 24, .BGEU)⟩
private theorem tailEndRow : siteAt tailEnd.offset = some tailEnd := rfl
private theorem tailTestRow : siteAt tailTest.offset = some tailTest := rfl

def suffixGateTrace (code : Addr) : List Event :=
  [Snappy.ReadLength.RISCV64.site code 812 2, Snappy.ReadLength.RISCV64.site code 814 4]

theorem ownsSuffixGate (start : Call) (past : List Event) :
    OwnsEvents (fun a => Borrowed start a 1) past (suffixGateTrace start.code) :=
  ownsInstructions start.code [(812, 2), (814, 4)] _ past

/-- Use the admitted input length as the final endpoint and skip
literal encoding when the pending interval is empty. -/
theorem suffixGate {start : Call} (entry : Entry image start) (a : Cursor start)
    (position : Nat) (inside : position ≤ start.input.length) (pc : a.cpu.pc = start.code + 812#64)
    (pending : a.cpu.reg 24 = BitVec.ofNat 64 position)
    (length : a.cpu.reg 18 = BitVec.ofNat 64 start.input.length) :
    ∃ after : Cursor start, Path image start.code (suffixGateTrace start.code) a.machine after.machine ∧
      after.cpu.pc = start.code + (if position < start.input.length then 818#64 else 1024#64) ∧
      after.cpu.reg 25 = BitVec.ofNat 64 start.input.length ∧
      (∀ r, r ≠ 25 → after.cpu.reg r = a.cpu.reg r) ∧ after.memory = a.memory := by
  obtain ⟨b, first, bCPU, bMem⟩ := a.regStep entry tailEndRow pc (retireMove _ _ a.registers 25 18)
  have bPC : b.cpu.pc = start.code + 814#64 := by
    simp only [bCPU, CPU.advance, pc_put, pc, BitVec.add_assoc]
    rfl
  have target : b.cpu.pc + (210 : BitVec 13).signExtend 64 = start.code + 1024#64 := by
    rw [bPC]
    change start.code + 814#64 + 210#64 = _
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (b.cpu.pc + (210 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [target]
    have even : start.code.toNat % 2 = 0 := by have h := entry.codeAlign; omega
    exact pcEven_offset even (by decide)
  obtain ⟨after, second, finalCPU, finalMem⟩ := b.branch entry tailTestRow bPC 24 18 210 .BGEU ⟨rfl, rfl⟩ aligned
  have bPos : b.cpu.reg 24 = BitVec.ofNat 64 position := by simpa [bCPU, reg_put] using pending
  have bLen : b.cpu.reg 18 = BitVec.ofNat 64 start.input.length := by simpa [bCPU, reg_put] using length
  have limit := entry.count
  have taken : branchTaken .BGEU (b.cpu.reg 24) (b.cpu.reg 18) = decide (start.input.length ≤ position) := by
    rw [branchTaken, bPos, bLen]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : position < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : start.input.length < 2 ^ 64)]
  have e0 : observed a.cpu tailEnd = Snappy.ReadLength.RISCV64.site start.code 812 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc]; rfl
  have e1 : observed b.cpu tailTest = Snappy.ReadLength.RISCV64.site start.code 814 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [bPC]; rfl
  have same (r : Reg) : after.cpu.reg r = b.cpu.reg r :=
    (congrArg (fun s : CPU => s.reg r) finalCPU).trans (reg_changePC _ _ _)
  refine ⟨after, .next (e0 ▸ first) (.next (e1 ▸ second) (.done _)), ?_, ?_, ?_, finalMem.trans bMem⟩
  · have falls : (b.cpu.advance 4).pc = start.code + 818#64 := by
      simp only [CPU.advance, bPC, BitVec.add_assoc]
      rfl
    rw [finalCPU, target, falls, taken]
    by_cases more : position < start.input.length
    · simp [more, show ¬start.input.length ≤ position by omega]
    · simp [more, show start.input.length ≤ position by omega]
  · rw [same]
    simpa [bCPU, reg_put] using length
  · intro r p25
    rw [same]
    by_cases zero : r = 0
    · subst r; rw [reg_zero, reg_zero]
    · simp only [bCPU, reg_advance, reg_put, ite_eq_right zero, ite_eq_right p25]

end Snappy.CompressBlock.RISCV64
