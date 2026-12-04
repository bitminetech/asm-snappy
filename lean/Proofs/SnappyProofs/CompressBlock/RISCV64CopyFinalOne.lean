import SnappyProofs.CompressBlock.RISCV64CopyOneStore

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

private def distanceHigh : Site := ⟨534, .base 0x008e5293, .SHIFTIOP (8, .Regidx 28, .Regidx 5, .SRLI)⟩
private def distanceTag : Site := ⟨538, .compressed 0x0296, .C_SLLI (5, .Regidx 5)⟩
private def lengthOfOne : Site := ⟨540, .base 0xffce8313, .ITYPE (-4, .Regidx 29, .Regidx 6, .ADDI)⟩
private def lengthTag : Site := ⟨544, .compressed 0x030a, .C_SLLI (2, .Regidx 6)⟩
private def combineTag : Site := ⟨546, .base 0x0062e2b3, .RTYPE (.Regidx 6, .Regidx 5, .Regidx 5, .OR)⟩
private def tagOneMarker : Site := ⟨550, .base 0x0012e293, .ITYPE (1, .Regidx 5, .Regidx 5, .ORI)⟩
private theorem distanceHighRow : siteAt distanceHigh.offset = some distanceHigh := rfl
private theorem distanceTagRow : siteAt distanceTag.offset = some distanceTag := rfl
private theorem lengthOfOneRow : siteAt lengthOfOne.offset = some lengthOfOne := rfl
private theorem lengthTagRow : siteAt lengthTag.offset = some lengthTag := rfl
private theorem combineTagRow : siteAt combineTag.offset = some combineTag := rfl
private theorem tagOneMarkerRow : siteAt tagOneMarker.offset = some tagOneMarker := rfl

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl

def oneTag (length distance : Addr) : BitVec 8 :=
  ((((distance >>> 8) <<< 5) ||| ((length + (-4#64)) <<< 2)) ||| 1#64).setWidth 8

def finalOnePrelude (code : Addr) : List Event :=
  [Snappy.ReadLength.RISCV64.site code 534 4, Snappy.ReadLength.RISCV64.site code 538 2,
   Snappy.ReadLength.RISCV64.site code 540 4, Snappy.ReadLength.RISCV64.site code 544 2,
   Snappy.ReadLength.RISCV64.site code 546 4, Snappy.ReadLength.RISCV64.site code 550 4]

def finalOneTrace (start : Call) (dest : Addr) : List Event :=
  finalOnePrelude start.code ++ copyOneStoreTrace start dest

theorem ownsFinalOne (start : Call) (dest : Addr) (past : List Event) :
    OwnsEvents (fun a => Borrowed start a 1) past (finalOneTrace start dest) :=
  OwnsEvents.append (ownsInstructions start.code
    [(534, 4), (538, 2), (540, 4), (544, 2), (546, 4), (550, 4)] _ past) (ownsOneStore start dest _)

private theorem prepareOne {start : Call} (entry : Entry image start) (a : Cursor start)
    (aPC : a.cpu.pc = start.code + 534#64) :
    ∃ after : Cursor start, Path image start.code (finalOnePrelude start.code) a.machine after.machine ∧
      after.cpu.pc = start.code + 554#64 ∧
      (after.cpu.reg 5).setWidth 8 = oneTag (a.cpu.reg 29) (a.cpu.reg 28) ∧
      (∀ r, r ≠ 5 → r ≠ 6 → after.cpu.reg r = a.cpu.reg r) ∧ after.memory = a.memory := by
  have act0 : RegisterRetires a.machine 4 distanceHigh.instruction
      ((a.cpu.put 5 (a.cpu.reg 28 >>> 8)).advance 4) := by
    apply retire_register_write _ _ a.registers
    exact run_SHIFTIOP _ _ (a.registers.next (a.cpu.advance 4).pc) 5 28 8 .SRLI
  obtain ⟨b, p0, bCPU, bMem⟩ := a.regStep entry distanceHighRow aPC act0
  have bPC : b.cpu.pc = start.code + 538#64 := by
    simp only [bCPU, CPU.advance, pc_put, aPC, BitVec.add_assoc]
    rfl
  obtain ⟨c, p1, cCPU, cMem⟩ := b.regStep entry distanceTagRow bPC (retire_C_SLLI_exact _ _ b.registers 5 5)
  have cPC : c.cpu.pc = start.code + 540#64 := by
    simp only [cCPU, CPU.advance, pc_put, bPC, BitVec.add_assoc]
    rfl
  have act2 : RegisterRetires c.machine 4 lengthOfOne.instruction
      ((c.cpu.put 6 (c.cpu.reg 29 + (-4 : BitVec 12).signExtend 64)).advance 4) := by
    apply retire_register_write _ _ c.registers
    exact run_ITYPE _ _ (c.registers.next (c.cpu.advance 4).pc) 6 29 (-4) .ADDI
  obtain ⟨d, p2, dCPU, dMem⟩ := c.regStep entry lengthOfOneRow cPC act2
  have dPC : d.cpu.pc = start.code + 544#64 := by
    simp only [dCPU, CPU.advance, pc_put, cPC, BitVec.add_assoc]
    rfl
  obtain ⟨e, p3, eCPU, eMem⟩ := d.regStep entry lengthTagRow dPC (retire_C_SLLI_exact _ _ d.registers 6 2)
  have ePC : e.cpu.pc = start.code + 546#64 := by
    simp only [eCPU, CPU.advance, pc_put, dPC, BitVec.add_assoc]
    rfl
  have act4 : RegisterRetires e.machine 4 combineTag.instruction
      ((e.cpu.put 5 (e.cpu.reg 5 ||| e.cpu.reg 6)).advance 4) := by
    apply retire_register_write _ _ e.registers
    exact run_RTYPE _ _ (e.registers.next (e.cpu.advance 4).pc) 5 5 6 .OR
  obtain ⟨f, p4, fCPU, fMem⟩ := e.regStep entry combineTagRow ePC act4
  have fPC : f.cpu.pc = start.code + 550#64 := by
    simp only [fCPU, CPU.advance, pc_put, ePC, BitVec.add_assoc]
    rfl
  have act5 : RegisterRetires f.machine 4 tagOneMarker.instruction
      ((f.cpu.put 5 (f.cpu.reg 5 ||| (1 : BitVec 12).signExtend 64)).advance 4) := by
    apply retire_register_write _ _ f.registers
    exact run_ITYPE _ _ (f.registers.next (f.cpu.advance 4).pc) 5 5 1 .ORI
  obtain ⟨g, p5, gCPU, gMem⟩ := f.regStep entry tagOneMarkerRow fPC act5
  have gPC : g.cpu.pc = start.code + 554#64 := by
    simp only [gCPU, CPU.advance, pc_put, fPC, BitVec.add_assoc]
    rfl
  have o0 : observed a.cpu distanceHigh = Snappy.ReadLength.RISCV64.site start.code 534 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [aPC]
    rfl
  have o1 : observed b.cpu distanceTag = Snappy.ReadLength.RISCV64.site start.code 538 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [bPC]
    rfl
  have o2 : observed c.cpu lengthOfOne = Snappy.ReadLength.RISCV64.site start.code 540 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [cPC]
    rfl
  have o3 : observed d.cpu lengthTag = Snappy.ReadLength.RISCV64.site start.code 544 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [dPC]
    rfl
  have o4 : observed e.cpu combineTag = Snappy.ReadLength.RISCV64.site start.code 546 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [ePC]
    rfl
  have o5 : observed f.cpu tagOneMarker = Snappy.ReadLength.RISCV64.site start.code 550 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [fPC]
    rfl
  have path5 := Path.next (o5 ▸ p5) (Path.done g.machine)
  have path4 := Path.next (o4 ▸ p4) path5
  have path3 := Path.next (o3 ▸ p3) path4
  have path2 := Path.next (o2 ▸ p2) path3
  have path1 := Path.next (o1 ▸ p1) path2
  have path0 := Path.next (o0 ▸ p0) path1

  refine ⟨g, path0, gPC, ?_, ?_, gMem.trans (fMem.trans (eMem.trans (dMem.trans (cMem.trans bMem))))⟩
  · simp [gCPU, fCPU, eCPU, dCPU, cCPU, bCPU, reg_put, oneTag]
  · intro r p5 p6
    by_cases zero : r = 0
    · subst r; rw [reg_zero, reg_zero]
    · simp only [gCPU, fCPU, eCPU, dCPU, cCPU, bCPU, reg_advance, reg_put, ite_eq_right zero,
        ite_eq_right p5, ite_eq_right p6]

/-- Compute the Type-1 tag before the linked two-byte output sequence. -/
theorem emitFinalOne {start : Call} (entry : Entry image start) (a : Cursor start)
    (pc : a.cpu.pc = start.code + 534#64) (room : start.targetRegion.contains (a.cpu.reg 21) 2) :
    ∃ after : Cursor start, Path image start.code (finalOneTrace start (a.cpu.reg 21)) a.machine after.machine ∧
      after.cpu.pc = start.code + 594#64 ∧ after.cpu.reg 21 = a.cpu.reg 21 + 2#64 ∧
      (∀ r, r ≠ 5 → r ≠ 6 → r ≠ 21 → after.cpu.reg r = a.cpu.reg r) ∧
      OutputWrites a.memory after.memory (a.cpu.reg 21) (oneBytes (oneTag (a.cpu.reg 29) (a.cpu.reg 28)) (a.cpu.reg 28)) := by
  obtain ⟨b, head, bPC, bTag, bKeep, bMem⟩ := prepareOne entry a pc
  have sameOut := bKeep 21 (by decide) (by decide)
  obtain ⟨after, tail, finalPC, finalOut, kept, written⟩ := storeCopyOne entry b bPC (sameOut.symm ▸ room)
  rw [sameOut] at tail
  refine ⟨after, Path.append head tail, finalPC, ?_, ?_, ?_⟩
  · rw [finalOut, sameOut]
  · intro r p5 p6 p21
    exact (kept r p21).trans (bKeep r p5 p6)
  · rwa [bMem, sameOut, bTag, bKeep 28 (by decide) (by decide)] at written

end Snappy.CompressBlock.RISCV64
