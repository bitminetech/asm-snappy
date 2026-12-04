import SnappyProofs.CompressBlock.RISCV64CopyTwo
import SnappyProofs.CompressBlock.RISCV64OutputBytes

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 14000000

private def tagAmount : Site := ⟨566, .base 0xfffe8313, .ITYPE (-1, .Regidx 29, .Regidx 6, .ADDI)⟩
private def tagShift : Site := ⟨570, .compressed 0x030a, .C_SLLI (2, .Regidx 6)⟩
private def tagType : Site := ⟨572, .base 0x00236313, .ITYPE (2, .Regidx 6, .Regidx 6, .ORI)⟩
private theorem amountRow : siteAt tagAmount.offset = some tagAmount := rfl
private theorem shiftRow : siteAt tagShift.offset = some tagShift := rfl
private theorem typeRow : siteAt tagType.offset = some tagType := rfl

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl

def twoTag (length : Addr) : BitVec 8 := (((length + (-1#64)) <<< 2) ||| 2#64).setWidth 8

def finalTwoPrelude (code : Addr) : List Event :=
  [Snappy.ReadLength.RISCV64.site code 566 4, Snappy.ReadLength.RISCV64.site code 570 2,
   Snappy.ReadLength.RISCV64.site code 572 4]

def finalTwoTrace (start : Call) (dest : Addr) : List Event :=
  finalTwoPrelude start.code ++ copyTwoTrace start .final dest

def twoBytes (tag : BitVec 8) (distance : Addr) : List UInt8 :=
  [UInt8.ofBitVec tag, UInt8.ofBitVec (distance.setWidth 8), UInt8.ofBitVec ((distance >>> 8).setWidth 8)]

theorem writeTwoBytes (m : Memory) (dest : Addr) (tag : BitVec 8) (distance : Addr) :
    OutputWrites m (copyTwoMemory m dest tag distance) dest (twoBytes tag distance) := by
  let a := UInt8.ofBitVec tag
  let b := UInt8.ofBitVec (distance.setWidth 8)
  let c := UInt8.ofBitVec ((distance >>> 8).setWidth 8)
  have low := OutputWrites.one m dest a
  have mid := OutputWrites.one (m.write8 dest a.toBitVec) (dest + 1#64) b
  have both : OutputWrites m ((m.write8 dest tag).write8 (dest + 1#64) b.toBitVec) dest [a, b] :=
    low.append mid (by simp)
  have high := OutputWrites.one ((m.write8 dest tag).write8 (dest + 1#64) b.toBitVec) (dest + 2#64) c
  exact both.append high (by simp)

theorem ownsFinalTwo (start : Call) (dest : Addr) (past : List Event) :
    OwnsEvents (fun a => Borrowed start a 1) past (finalTwoTrace start dest) :=
  OwnsEvents.append (ownsInstructions start.code [(566, 4), (570, 2), (572, 4)] _ past) (ownCopyTwo start .final dest _)

/-- Compute the final Type-2 tag and execute its three-byte output. -/
theorem emitFinalTwo {start : Call} (entry : Entry image start) (a : Cursor start)
    (pc : a.cpu.pc = start.code + 566#64) (room : start.targetRegion.contains (a.cpu.reg 21) 3) :
    ∃ after : Cursor start, Path image start.code (finalTwoTrace start (a.cpu.reg 21)) a.machine after.machine ∧
      after.cpu.pc = start.code + 594#64 ∧ after.cpu.reg 21 = a.cpu.reg 21 + 3#64 ∧
      (∀ r, r ≠ 5 → r ≠ 6 → r ≠ 21 → after.cpu.reg r = a.cpu.reg r) ∧
      OutputWrites a.memory after.memory (a.cpu.reg 21) (twoBytes (twoTag (a.cpu.reg 29)) (a.cpu.reg 28)) := by
  have subtract : RegisterRetires a.machine 4 tagAmount.instruction
      ((a.cpu.put 6 (a.cpu.reg 29 + (-1 : BitVec 12).signExtend 64)).advance 4) := by
    apply retire_register_write _ _ a.registers
    exact run_ITYPE _ _ (a.registers.next (a.cpu.advance 4).pc) 6 29 (-1) .ADDI
  obtain ⟨b, p0, bCPU, bMem⟩ := a.regStep entry amountRow pc subtract
  have bPC : b.cpu.pc = start.code + 570#64 := by
    simp only [bCPU, CPU.advance, pc_put, pc, BitVec.add_assoc]
    rfl
  obtain ⟨c, p1, cCPU, cMem⟩ := b.regStep entry shiftRow bPC (retire_C_SLLI_exact _ _ b.registers 6 2)
  have cPC : c.cpu.pc = start.code + 572#64 := by
    simp only [cCPU, CPU.advance, pc_put, bPC, BitVec.add_assoc]
    rfl
  have marker : RegisterRetires c.machine 4 tagType.instruction
      ((c.cpu.put 6 (c.cpu.reg 6 ||| (2 : BitVec 12).signExtend 64)).advance 4) := by
    apply retire_register_write _ _ c.registers
    exact run_ITYPE _ _ (c.registers.next (c.cpu.advance 4).pc) 6 6 2 .ORI
  obtain ⟨d, p2, dCPU, dMem⟩ := c.regStep entry typeRow cPC marker
  have dPC : d.cpu.pc = start.code + BitVec.ofNat 64 CopyTwoCode.final.offset := by
    simp only [dCPU, CPU.advance, pc_put, cPC, BitVec.add_assoc]
    rfl
  have original (r : Reg) (p6 : r ≠ 6) : d.cpu.reg r = a.cpu.reg r := by
    by_cases zero : r = 0
    · subst r; rw [reg_zero, reg_zero]
    · simp only [dCPU, cCPU, bCPU, reg_advance, reg_put, ite_eq_right zero, ite_eq_right p6]
  obtain ⟨after, stores, finalPC, finalOut, kept, finalMem⟩ :=
    storeCopyTwo entry d .final dPC ((original 21 (by decide)).symm ▸ room)
  rw [original 21 (by decide)] at stores
  have e0 : observed a.cpu tagAmount = Snappy.ReadLength.RISCV64.site start.code 566 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc]; rfl
  have e1 : observed b.cpu tagShift = Snappy.ReadLength.RISCV64.site start.code 570 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [bPC]; rfl
  have e2 : observed c.cpu tagType = Snappy.ReadLength.RISCV64.site start.code 572 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [cPC]; rfl
  refine ⟨after, .next (e0 ▸ p0) (.next (e1 ▸ p1) (.next (e2 ▸ p2) stores)),
    finalPC, ?_, ?_, ?_⟩
  · rw [finalOut, original 21 (by decide)]
  · intro r p5 p6 p21
    exact (kept r p5 p21).trans (original r p6)
  · have tag : (d.cpu.reg CopyTwoCode.final.tag).setWidth 8 = twoTag (a.cpu.reg 29) := by
      change (d.cpu.reg 6).setWidth 8 = _
      simp [dCPU, cCPU, bCPU, reg_put, twoTag]
    rw [finalMem, dMem, cMem, bMem, original 21 (by decide), original 28 (by decide), tag]
    exact writeTwoBytes _ _ _ _

end Snappy.CompressBlock.RISCV64
