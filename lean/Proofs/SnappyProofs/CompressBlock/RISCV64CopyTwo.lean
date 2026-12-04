import SnappyProofs.CompressBlock.RISCV64Stores
import SnappyProofs.CompressBlock.RISCV64Control
import SnappyProofs.CompressBlock.RISCV64Trace

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.GetUncompressedLength.RISCV64 (containedAt)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 13000000

inductive CopyTwoCode where
  | full
  | split
  | final

def CopyTwoCode.offset : CopyTwoCode → Nat
  | .full => 462
  | .split => 498
  | .final => 576

def CopyTwoCode.tag : CopyTwoCode → Reg
  | .final => 6
  | _ => 5

private def tagStore (site : CopyTwoCode) : Site :=
  ⟨site.offset, .base (match site with | .final => 0x006a8023 | _ => 0x005a8023),
    .STORE (0, .Regidx site.tag, .Regidx 21, 1)⟩

private def lowStore (site : CopyTwoCode) : Site :=
  ⟨site.offset + 4, .base 0x01ca80a3, .STORE (1, .Regidx 28, .Regidx 21, 1)⟩

private def splitDistance (site : CopyTwoCode) : Site :=
  ⟨site.offset + 8, .base 0x008e5293, .SHIFTIOP (8, .Regidx 28, .Regidx 5, .SRLI)⟩

private def highStore (site : CopyTwoCode) : Site :=
  ⟨site.offset + 12, .base 0x005a8123, .STORE (2, .Regidx 5, .Regidx 21, 1)⟩

private def advanceOutput (site : CopyTwoCode) : Site :=
  ⟨site.offset + 16, .compressed 0x0a8d, .C_ADDI (3, .Regidx 21)⟩

private theorem copyRows (site : CopyTwoCode) :
    siteAt (tagStore site).offset = some (tagStore site) ∧
    siteAt (lowStore site).offset = some (lowStore site) ∧
    siteAt (splitDistance site).offset = some (splitDistance site) ∧
    siteAt (highStore site).offset = some (highStore site) ∧
    siteAt (advanceOutput site).offset = some (advanceOutput site) := by
  cases site <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl

private theorem plusOffset (base : Addr) (offset width : Nat) :
    base + BitVec.ofNat 64 offset + BitVec.ofNat 64 width = base + BitVec.ofNat 64 (offset + width) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

def copyTwoMemory (memory : Memory) (dest : Addr) (tag : BitVec 8) (distance : Addr) : Memory :=
  ((memory.write8 dest tag).write8 (dest + 1#64) (distance.setWidth 8)).write8
    (dest + 2#64) ((distance >>> 8).setWidth 8)

def copyTwoTrace (start : Call) (site : CopyTwoCode) (dest : Addr) : List Event :=
  [Snappy.ReadLength.RISCV64.site start.code site.offset 4 [⟨.write, dest, 1⟩],
   Snappy.ReadLength.RISCV64.site start.code (site.offset + 4) 4 [⟨.write, dest + 1#64, 1⟩],
   Snappy.ReadLength.RISCV64.site start.code (site.offset + 8) 4,
   Snappy.ReadLength.RISCV64.site start.code (site.offset + 12) 4 [⟨.write, dest + 2#64, 1⟩],
   Snappy.ReadLength.RISCV64.site start.code (site.offset + 16) 2]

theorem ownCopyTwo (start : Call) (site : CopyTwoCode) (dest : Addr) (past : List Event) :
    OwnsEvents (fun addr => Borrowed start addr 1) past (copyTwoTrace start site dest) := by
  apply OwnsEvents.noWritesNeeded
  intro event member op seen read lane fits
  simp only [copyTwoTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  all_goals
    have written :=  read_in_data seen read
    simp only [List.mem_singleton, List.not_mem_nil] at written
    all_goals subst op <;> cases read

/-- The shared Type-2 payload path stores the tag and the distance's low
and high bytes, using exactly the three granted output addresses. -/
theorem storeCopyTwo {start : Call} (entry : Entry image start) (a : Cursor start) (site : CopyTwoCode)
    (pc : a.cpu.pc = start.code + BitVec.ofNat 64 site.offset)
    (room : start.targetRegion.contains (a.cpu.reg 21) 3) :
    ∃ after : Cursor start, Path image start.code (copyTwoTrace start site (a.cpu.reg 21)) a.machine after.machine ∧
      after.cpu.pc = start.code + BitVec.ofNat 64 (site.offset + 18) ∧
      after.cpu.reg 21 = a.cpu.reg 21 + 3#64 ∧
      (∀ r, r ≠ 5 → r ≠ 21 → after.cpu.reg r = a.cpu.reg r) ∧
      after.memory = copyTwoMemory a.memory (a.cpu.reg 21) ((a.cpu.reg site.tag).setWidth 8) (a.cpu.reg 28) := by
  obtain ⟨row0, row1, row2, row3, row4⟩ := copyRows site
  have targetValid := entry.regions start.targetRegion (by simp)
  have byte0 : Writable start (a.cpu.reg 21 + (0 : BitVec 12).signExtend 64) 1 := by
    have lane := (containedAt targetValid room (i := 0) (by decide)).2
    exact .inr (.inr (.inl lane))
  obtain ⟨b, p0, bCPU, bMem⟩ := a.store8 entry (site := tagStore site) row0 pc 21 site.tag 0 ⟨rfl, rfl⟩ byte0
  have bPC : b.cpu.pc = start.code + BitVec.ofNat 64 (lowStore site).offset := by
    rw [bCPU, CPU.advance, pc, plusOffset]
    rfl
  have dest1 : b.cpu.reg 21 + (1 : BitVec 12).signExtend 64 = a.cpu.reg 21 + 1#64 := by
    rw [bCPU, reg_advance]
    rfl
  have byte1 : Writable start (b.cpu.reg 21 + (1 : BitVec 12).signExtend 64) 1 := by
    rw [dest1]
    exact .inr (.inr (.inl (containedAt targetValid room (i := 1) (by decide)).2))
  obtain ⟨c, p1, cCPU, cMem⟩ := b.store8 entry row1 bPC 21 28 1 ⟨rfl, rfl⟩ byte1
  have cPC : c.cpu.pc = start.code + BitVec.ofNat 64 (splitDistance site).offset := by
    rw [cCPU, CPU.advance, bPC, plusOffset]
    rfl
  have calculate : RegisterRetires c.machine 4 (splitDistance site).instruction
      ((c.cpu.put 5 (c.cpu.reg 28 >>> 8)).advance 4) := by
    apply retire_register_write _ _ c.registers
    exact run_SHIFTIOP _ _ (c.registers.next (c.cpu.advance 4).pc) 5 28 8 .SRLI
  obtain ⟨d, p2, dCPU, dMem⟩ := c.regStep entry row2 cPC calculate
  have dPC : d.cpu.pc = start.code + BitVec.ofNat 64 (highStore site).offset := by
    rw [dCPU, CPU.advance, pc_put, cPC, plusOffset]
    rfl
  have dest2 : d.cpu.reg 21 + (2 : BitVec 12).signExtend 64 = a.cpu.reg 21 + 2#64 := by
    simp [dCPU, cCPU, bCPU, reg_put]
  have byte2 : Writable start (d.cpu.reg 21 + (2 : BitVec 12).signExtend 64) 1 := by
    rw [dest2]
    exact .inr (.inr (.inl (containedAt targetValid room (i := 2) (by decide)).2))
  obtain ⟨e, p3, eCPU, eMem⟩ := d.store8 entry row3 dPC 21 5 2 ⟨rfl, rfl⟩ byte2
  have ePC : e.cpu.pc = start.code + BitVec.ofNat 64 (advanceOutput site).offset := by
    rw [eCPU, CPU.advance, dPC, plusOffset]
    rfl
  obtain ⟨after, p4, finalCPU, finalMem⟩ := e.regStep entry row4 ePC
    (retire_C_ADDI_exact _ _ e.registers 21 3)
  have ev0 : observed a.cpu (tagStore site) =
      Snappy.ReadLength.RISCV64.site start.code site.offset 4 [⟨.write, a.cpu.reg 21, 1⟩] := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc]
    change Snappy.ReadLength.RISCV64.instructionFetch _ 4 ++
      [⟨.write, a.cpu.reg 21 + (0 : BitVec 12).signExtend 64, 1⟩] = _
    rw [show (0 : BitVec 12).signExtend 64 = 0#64 by decide, BitVec.add_zero]
  have ev1 : observed b.cpu (lowStore site) =
      Snappy.ReadLength.RISCV64.site start.code (site.offset + 4) 4 [⟨.write, a.cpu.reg 21 + 1#64, 1⟩] := by
    change Snappy.ReadLength.RISCV64.instructionFetch b.cpu.pc 4 ++
      [⟨.write, b.cpu.reg 21 + (1 : BitVec 12).signExtend 64, 1⟩] = _
    rw [bPC, dest1]
    rfl
  have ev2 : observed c.cpu (splitDistance site) = Snappy.ReadLength.RISCV64.site start.code (site.offset + 8) 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [cPC]
    rfl
  have ev3 : observed d.cpu (highStore site) =
      Snappy.ReadLength.RISCV64.site start.code (site.offset + 12) 4 [⟨.write, a.cpu.reg 21 + 2#64, 1⟩] := by
    change Snappy.ReadLength.RISCV64.instructionFetch d.cpu.pc 4 ++
      [⟨.write, d.cpu.reg 21 + (2 : BitVec 12).signExtend 64, 1⟩] = _
    rw [dPC, dest2]
    rfl
  have ev4 : observed e.cpu (advanceOutput site) = Snappy.ReadLength.RISCV64.site start.code (site.offset + 16) 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [ePC]
    rfl
  refine ⟨after, .next (ev0 ▸ p0) (.next (ev1 ▸ p1) (.next (ev2 ▸ p2) (.next (ev3 ▸ p3)
    (.next (ev4 ▸ p4) (.done _))))), ?_, ?_, ?_, ?_⟩
  · rw [finalCPU, CPU.advance, pc_put, ePC, plusOffset]
    rfl
  · simp [finalCPU, eCPU, dCPU, cCPU, bCPU, reg_put]
  · intro r p5 p21
    by_cases zero : r = (0 : Reg)
    · subst r; rw [reg_zero, reg_zero]
    · simp only [finalCPU, eCPU, dCPU, cCPU, bCPU, reg_advance, reg_put, ite_eq_right zero,
        ite_eq_right p5, ite_eq_right p21]
  · rw [finalMem, eMem, dMem, cMem, bMem, dest2, dest1]
    simp [copyTwoMemory, dCPU, cCPU, bCPU, reg_put]

end Snappy.CompressBlock.RISCV64
