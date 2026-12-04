import SnappyProofs.CompressBlock.RISCV64OutputBytes

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.GetUncompressedLength.RISCV64 (containedAt)
open Snappy.ReadLength.RISCV64 (Event pcEven_offset)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private def storeTagOne : Site := ⟨554, .base 0x005a8023, .STORE (0, .Regidx 5, .Regidx 21, 1)⟩
private def storeDistanceOne : Site := ⟨558, .base 0x01ca80a3, .STORE (1, .Regidx 28, .Regidx 21, 1)⟩
private def advanceOne : Site := ⟨562, .compressed 0x0a89, .C_ADDI (2, .Regidx 21)⟩
private def finishOne : Site := ⟨564, .compressed 0xa839, .C_J 15⟩
private theorem storeTagRow : siteAt storeTagOne.offset = some storeTagOne := rfl
private theorem storeDistanceRow : siteAt storeDistanceOne.offset = some storeDistanceOne := rfl
private theorem advanceRow : siteAt advanceOne.offset = some advanceOne := rfl
private theorem finishRow : siteAt finishOne.offset = some finishOne := rfl

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl
@[simp] private theorem reg_changePC (s : CPU) (pc : Addr) (r : Reg) :
    ({s with pc} : CPU).reg r = s.reg r := rfl

def oneBytes (tag : BitVec 8) (distance : Addr) : List UInt8 :=
  [UInt8.ofBitVec tag, UInt8.ofBitVec (distance.setWidth 8)]

def copyOneStoreTrace (start : Call) (dest : Addr) : List Event :=
  [Snappy.ReadLength.RISCV64.site start.code 554 4 [⟨.write, dest, 1⟩],
   Snappy.ReadLength.RISCV64.site start.code 558 4 [⟨.write, dest + 1#64, 1⟩],
   Snappy.ReadLength.RISCV64.site start.code 562 2,
   Snappy.ReadLength.RISCV64.site start.code 564 2]

theorem ownsOneStore (start : Call) (dest : Addr) (past : List Event) :
    OwnsEvents (fun a => Borrowed start a 1) past (copyOneStoreTrace start dest) := by
  apply OwnsEvents.noWritesNeeded
  intro event member op used read lane fits
  simp only [copyOneStoreTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  all_goals
    have matchOp := read_in_data used read
    simp only [List.mem_singleton, List.not_mem_nil] at matchOp
  all_goals subst op; cases read

private theorem exitCopyOne {start : Call} (entry : Entry image start) (a : Cursor start)
    (pc : a.cpu.pc = start.code + 564#64) :
    ∃ after : Cursor start, Path image start.code [Snappy.ReadLength.RISCV64.site start.code 564 2]
      a.machine after.machine ∧ after.cpu.pc = start.code + 594#64 ∧
      (∀ r, after.cpu.reg r = a.cpu.reg r) ∧ after.memory = a.memory := by
  have target : a.cpu.pc + (jumpImmediate 15).signExtend 64 = start.code + 594#64 := by
    rw [pc]
    change start.code + 564#64 + 30#64 = _
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (a.cpu.pc + (jumpImmediate 15).signExtend 64) 0 = 0#1 := by
    rw [target]
    have even : start.code.toNat % 2 = 0 := by have h := entry.codeAlign; omega
    exact pcEven_offset even (by decide)
  obtain ⟨after, ran, finalCPU, finalMem⟩ := a.jump entry finishRow pc 15 ⟨rfl, rfl⟩ aligned
  have event : observed a.cpu finishOne = Snappy.ReadLength.RISCV64.site start.code 564 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc]
    rfl
  refine ⟨after, .next (event ▸ ran) (.done _), ?_, ?_, finalMem⟩
  · rw [finalCPU]; exact target
  · intro r
    exact (congrArg (fun s : CPU => s.reg r) finalCPU).trans (reg_changePC _ _ _)

/-- Write a prepared Type-1 tag and distance byte, advancing to the
same continuation as the Type-2 encoder. -/
theorem storeCopyOne {start : Call} (entry : Entry image start) (a : Cursor start)
    (pc : a.cpu.pc = start.code + 554#64) (room : start.targetRegion.contains (a.cpu.reg 21) 2) :
    ∃ after : Cursor start, Path image start.code (copyOneStoreTrace start (a.cpu.reg 21)) a.machine after.machine ∧
      after.cpu.pc = start.code + 594#64 ∧ after.cpu.reg 21 = a.cpu.reg 21 + 2#64 ∧
      (∀ r, r ≠ 21 → after.cpu.reg r = a.cpu.reg r) ∧
      OutputWrites a.memory after.memory (a.cpu.reg 21) (oneBytes ((a.cpu.reg 5).setWidth 8) (a.cpu.reg 28)) := by
  have facts := entry.regions start.targetRegion (by simp)
  have aLoc : a.cpu.reg 21 + (0 : BitVec 12).signExtend 64 = a.cpu.reg 21 := by simp
  have aRoom : Writable start (a.cpu.reg 21 + (0 : BitVec 12).signExtend 64) 1 := by
    rw [aLoc]
    exact .inr (.inr (.inl (by simpa only [BitVec.add_zero] using (containedAt facts room (i := 0) (by decide)).2)))
  obtain ⟨b, first, bCPU, bMem⟩ := a.store8 entry storeTagRow pc 21 5 0 ⟨rfl, rfl⟩ aRoom
  have bPC : b.cpu.pc = start.code + 558#64 := by
    simp only [bCPU, CPU.advance, pc, BitVec.add_assoc]
    rfl
  have bAddr : b.cpu.reg 21 + (1 : BitVec 12).signExtend 64 = a.cpu.reg 21 + 1#64 := by rw [bCPU, reg_advance]; rfl
  have bRoom : Writable start (b.cpu.reg 21 + (1 : BitVec 12).signExtend 64) 1 := by
    rw [bAddr]
    exact .inr (.inr (.inl (containedAt facts room (i := 1) (by decide)).2))
  obtain ⟨c, second, cCPU, cMem⟩ := b.store8 entry storeDistanceRow bPC 21 28 1 ⟨rfl, rfl⟩ bRoom
  have cPC : c.cpu.pc = start.code + 562#64 := by
    simp only [cCPU, CPU.advance, bPC, BitVec.add_assoc]
    rfl
  obtain ⟨d, third, dCPU, dMem⟩ := c.regStep entry advanceRow cPC (retire_C_ADDI_exact _ _ c.registers 21 2)
  have dPC : d.cpu.pc = start.code + 564#64 := by
    simp only [dCPU, CPU.advance, pc_put, cPC, BitVec.add_assoc]
    rfl
  obtain ⟨after, tail, finalPC, held, finalMem⟩ := exitCopyOne entry d dPC
  have e0 : observed a.cpu storeTagOne =
      Snappy.ReadLength.RISCV64.site start.code 554 4 [⟨.write, a.cpu.reg 21, 1⟩] := by
    change Snappy.ReadLength.RISCV64.instructionFetch a.cpu.pc 4 ++
      [⟨.write, a.cpu.reg 21 + (0 : BitVec 12).signExtend 64, 1⟩] = _
    rw [pc, aLoc]
    rfl
  have e1 : observed b.cpu storeDistanceOne =
      Snappy.ReadLength.RISCV64.site start.code 558 4 [⟨.write, a.cpu.reg 21 + 1#64, 1⟩] := by
    change Snappy.ReadLength.RISCV64.instructionFetch b.cpu.pc 4 ++
      [⟨.write, b.cpu.reg 21 + (1 : BitVec 12).signExtend 64, 1⟩] = _
    rw [bPC, bAddr]
    rfl
  have e2 : observed c.cpu advanceOne = Snappy.ReadLength.RISCV64.site start.code 562 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [cPC]
    rfl
  refine ⟨after, .next (e0 ▸ first) (.next (e1 ▸ second) (.next (e2 ▸ third) tail)), finalPC, ?_, ?_, ?_⟩
  · rw [held]
    simp [dCPU, cCPU, bCPU, reg_put]
  · intro r p21
    rw [held]
    by_cases zero : r = 0
    · subst r; rw [reg_zero, reg_zero]
    · simp only [dCPU, cCPU, bCPU, reg_advance, reg_put, ite_eq_right zero, ite_eq_right p21]
  · rw [finalMem, dMem, cMem, bMem, bAddr, aLoc, bCPU, reg_advance]
    exact (OutputWrites.one a.memory (a.cpu.reg 21) (UInt8.ofBitVec ((a.cpu.reg 5).setWidth 8))).append
      (OutputWrites.one _ (a.cpu.reg 21 + 1#64) (UInt8.ofBitVec ((a.cpu.reg 28).setWidth 8))) (by simp)

end Snappy.CompressBlock.RISCV64
