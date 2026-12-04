import SnappyProofs.CompressBlock.RISCV64HeaderShort
import SnappyProofs.CompressBlock.RISCV64Trace

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event pcEven_offset)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private def readCount (loop : LiteralLoop) : Site :=
  ⟨loop.header, .base 0x418c82b3, .RTYPE (.Regidx 24, .Regidx 25, .Regidx 5, .SUB)⟩
private def removeOne (loop : LiteralLoop) : Site :=
  ⟨loop.header + 4, .compressed 0x12fd, .C_ADDI (-1, .Regidx 5)⟩
private def shortLimit (loop : LiteralLoop) : Site :=
  ⟨loop.header + 6, .base 0x03c00313, .ITYPE (60, .Regidx 0, .Regidx 6, .ADDI)⟩
private def shortBranch (loop : LiteralLoop) : Site :=
  ⟨loop.header + 10, .base 0x0062f863, .BTYPE (16, .Regidx 6, .Regidx 5, .BGEU)⟩
private def mediumLimit (loop : LiteralLoop) : Site :=
  ⟨loop.header + 26, .base 0x10000313, .ITYPE (256, .Regidx 0, .Regidx 6, .ADDI)⟩
private def mediumBranch (loop : LiteralLoop) : Site :=
  ⟨loop.header + 30, .base 0x0062fa63, .BTYPE (20, .Regidx 6, .Regidx 5, .BGEU)⟩

private theorem wideRows (loop : LiteralLoop) :
    siteAt (readCount loop).offset = some (readCount loop) ∧
    siteAt (removeOne loop).offset = some (removeOne loop) ∧
    siteAt (shortLimit loop).offset = some (shortLimit loop) ∧
    siteAt (shortBranch loop).offset = some (shortBranch loop) ∧
    siteAt (mediumLimit loop).offset = some (mediumLimit loop) ∧
    siteAt (mediumBranch loop).offset = some (mediumBranch loop) := by
  cases loop <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem retireImmediateConstant {start : Call} (c : Cursor start) (dst : Reg) (imm : BitVec 12) :
    RegisterRetires c.machine 4 (.ITYPE (imm, .Regidx 0, .Regidx dst, .ADDI))
      ((c.cpu.put dst (imm.signExtend 64)).advance 4) := by
  apply retire_register_write _ _ c.registers
  have actual := run_ITYPE _ _ (c.registers.next (c.cpu.advance 4).pc) dst 0 imm .ADDI
  dsimp only at actual
  rw [reg_zero, show (0 : Addr) + imm.signExtend 64 = imm.signExtend 64 from BitVec.zero_add _] at actual
  exact actual

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl
@[simp] private theorem reg_changePC (s : CPU) (pc : Addr) (r : Reg) :
    ({s with pc} : CPU).reg r = s.reg r := rfl

private theorem pcAdd (base : Addr) (offset width : Nat) :
    base + BitVec.ofNat 64 offset + BitVec.ofNat 64 width =
      base + BitVec.ofNat 64 (offset + width) := by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

private def wideRowsTrace (loop : LiteralLoop) : List (Nat × Nat) :=
  [(loop.header, 4), (loop.header + 4, 2), (loop.header + 6, 4),
   (loop.header + 10, 4), (loop.header + 26, 4), (loop.header + 30, 4)]

def wideHeaderPrefixTrace (code : Addr) (loop : LiteralLoop) : List Event :=
  (wideRowsTrace loop).map (fun (offset, width) => Snappy.ReadLength.RISCV64.site code offset width)

theorem ownsWideHeaderPrefix (start : Call) (loop : LiteralLoop) (past : List Event) :
    Snappy.UncompressBlock.RISCV64.OwnsEvents (fun a => Borrowed start a 1) past
      (wideHeaderPrefixTrace start.code loop) := ownsInstructions start.code (wideRowsTrace loop) _ past

structure WideHeaderPrefix (start : Call) (before after : Cursor start) (loop : LiteralLoop)
    (length : Nat) : Prop where
  ran : Path image start.code (wideHeaderPrefixTrace start.code loop) before.machine after.machine
  pc : after.cpu.pc = start.code + BitVec.ofNat 64 (loop.header + if length ≤ 256 then 34 else 50)
  count : after.cpu.reg 5 = BitVec.ofNat 64 (length - 1)
  kept : ∀ r, r ≠ 5 → r ≠ 6 → after.cpu.reg r = before.cpu.reg r
  memory : after.memory = before.memory

private def wideTailTrace (code : Addr) (loop : LiteralLoop) : List Event :=
  [Snappy.ReadLength.RISCV64.site code (loop.header + 26) 4,
   Snappy.ReadLength.RISCV64.site code (loop.header + 30) 4]

private theorem selectWideTail {start : Call} (entry : Entry image start) (e : Cursor start)
    (loop : LiteralLoop) (length : Nat) (fits : length ≤ 65536)
    (pc : e.cpu.pc = start.code + BitVec.ofNat 64 (loop.header + 26))
    (count : e.cpu.reg 5 = BitVec.ofNat 64 (length - 1)) :
    ∃ after : Cursor start, Path image start.code (wideTailTrace start.code loop) e.machine after.machine ∧
      after.cpu.pc = start.code + BitVec.ofNat 64 (loop.header + if length ≤ 256 then 34 else 50) ∧
      (∀ r, r ≠ 6 → after.cpu.reg r = e.cpu.reg r) ∧ after.memory = e.memory := by
  obtain ⟨_, _, _, _, row4, row5⟩ := wideRows loop
  have even : start.code.toNat % 2 = 0 := by have h := entry.codeAlign; omega
  obtain ⟨f, p4, fCPU, fMem⟩ := e.regStep entry row4 pc (retireImmediateConstant e 6 256)
  have fPC : f.cpu.pc = start.code + BitVec.ofNat 64 (mediumBranch loop).offset := by
    rw [fCPU, CPU.advance, pc_put, pc, pcAdd]
    rfl
  have fCount : f.cpu.reg 5 = BitVec.ofNat 64 (length - 1) := by
    rw [fCPU, reg_advance, reg_put]
    exact count
  have fLimit : f.cpu.reg 6 = 256#64 := by simp [fCPU, reg_put]
  have secondTaken : branchTaken .BGEU (f.cpu.reg 5) (f.cpu.reg 6) = decide (256 < length) := by
    rw [fCount, fLimit]
    have small : (BitVec.ofNat 64 (length - 1)).toNat = length - 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [branchTaken, small, show (256#64 : Addr).toNat = 256 by decide]
    exact congrArg (fun p : Bool => p) (show decide (256 ≤ length - 1) = decide (256 < length) from by
      by_cases above : 256 < length
      · rw [decide_eq_true (by omega : 256 ≤ length - 1), decide_eq_true above]
      · rw [decide_eq_false (by omega : ¬256 ≤ length - 1), decide_eq_false above])
  have dst1 : f.cpu.pc + (20 : BitVec 13).signExtend 64 = start.code + BitVec.ofNat 64 (loop.header + 50) := by
    rw [fPC]
    change _ + BitVec.ofNat 64 20 = _
    rw [pcAdd]
    rfl
  have aligned1 : Sail.BitVec.access (f.cpu.pc + (20 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [dst1]
    apply pcEven_offset even
    cases loop <;> decide
  obtain ⟨after, p5, finalCPU, finalMem⟩ := f.branch entry row5 fPC 5 6 20 .BGEU ⟨rfl, rfl⟩ aligned1
  have o4 : observed e.cpu (mediumLimit loop) = Snappy.ReadLength.RISCV64.site start.code (loop.header + 26) 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc]
    rfl
  have o5 : observed f.cpu (mediumBranch loop) = Snappy.ReadLength.RISCV64.site start.code (loop.header + 30) 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [fPC]
    rfl
  have ran : Path image start.code (wideTailTrace start.code loop) e.machine after.machine := by
    change Path image start.code
      [Snappy.ReadLength.RISCV64.site start.code (loop.header + 26) 4,
       Snappy.ReadLength.RISCV64.site start.code (loop.header + 30) 4] _ _
    exact .next (o4 ▸ p4) (.next (o5 ▸ p5) (.done _))
  refine ⟨after, ran, ?_, ?_, finalMem.trans fMem⟩
  · have continues : (f.cpu.advance 4).pc = start.code + BitVec.ofNat 64 (loop.header + 34) := by
      rw [CPU.advance, fPC, pcAdd]
      rfl
    rw [finalCPU, secondTaken, dst1, continues]
    by_cases medium : length ≤ 256 <;> simp [medium, show (256 < length) ↔ ¬length ≤ 256 by omega]
  · intro r p6
    have saved : after.cpu.reg r = f.cpu.reg r :=
      (congrArg (fun s : CPU => s.reg r) finalCPU).trans (reg_changePC _ _ _)
    by_cases zero : r = 0
    · subst r; rw [reg_zero, reg_zero]
    · simp only [saved, fCPU, reg_advance, reg_put, ite_eq_right zero, ite_eq_right p6]

/-- The two fetched length tests select where the extra literal bytes
are written. The length-minus-one stays live for either encoding. -/
theorem selectWideHeader {start : Call} (entry : Entry image start) (a : Cursor start) (loop : LiteralLoop)
    (length : Nat) (large : 60 < length) (fits : length ≤ 65536)
    (pc : a.cpu.pc = start.code + BitVec.ofNat 64 loop.header)
    (interval : a.cpu.reg 25 - a.cpu.reg 24 = BitVec.ofNat 64 length) :
    ∃ after : Cursor start, WideHeaderPrefix start a after loop length := by
  obtain ⟨row0, row1, row2, row3, _, _⟩ := wideRows loop
  have subtract : RegisterRetires a.machine 4 (readCount loop).instruction
      ((a.cpu.put 5 (a.cpu.reg 25 - a.cpu.reg 24)).advance 4) := by
    apply retire_register_write _ _ a.registers
    exact run_RTYPE _ _ (a.registers.next (a.cpu.advance 4).pc) 5 25 24 .SUB
  obtain ⟨b, p0, bCPU, bMem⟩ := a.regStep entry row0 pc subtract
  have bPC : b.cpu.pc = start.code + BitVec.ofNat 64 (removeOne loop).offset := by
    rw [bCPU, CPU.advance, pc_put, pc, pcAdd]
    rfl
  obtain ⟨c, p1, cCPU, cMem⟩ := b.regStep entry row1 bPC (retire_C_ADDI_exact _ _ b.registers 5 (-1))
  have cPC : c.cpu.pc = start.code + BitVec.ofNat 64 (shortLimit loop).offset := by
    rw [cCPU, CPU.advance, pc_put, bPC, pcAdd]
    rfl
  obtain ⟨d, p2, dCPU, dMem⟩ := c.regStep entry row2 cPC (retireImmediateConstant c 6 60)
  have dPC : d.cpu.pc = start.code + BitVec.ofNat 64 (shortBranch loop).offset := by
    rw [dCPU, CPU.advance, pc_put, cPC, pcAdd]
    rfl
  have dCount : d.cpu.reg 5 = BitVec.ofNat 64 (length - 1) := by
    have raw : d.cpu.reg 5 = (a.cpu.reg 25 - a.cpu.reg 24) + (-1#64) := by
      simp [dCPU, cCPU, bCPU, reg_put]
    rw [raw, interval]
    have sum : BitVec.ofNat 64 (length - 1) + 1#64 = BitVec.ofNat 64 length := by
      change _ + BitVec.ofNat 64 1 = _
      rw [BitVec.ofNat_add_ofNat, Nat.sub_add_cancel (by omega)]
    rw [← sum, BitVec.add_assoc, show (1#64 : Addr) + (-1#64) = 0#64 by decide, BitVec.add_zero]
  have dLimit : d.cpu.reg 6 = 60#64 := by simp [dCPU, reg_put]
  have firstTaken : branchTaken .BGEU (d.cpu.reg 5) (d.cpu.reg 6) = true := by
    rw [dCount, dLimit]
    simp only [branchTaken, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : length - 1 < 2 ^ 64)]
    exact decide_eq_true (by omega)
  have dst0 : d.cpu.pc + (16 : BitVec 13).signExtend 64 =
      start.code + BitVec.ofNat 64 (mediumLimit loop).offset := by
    rw [dPC]
    change _ + BitVec.ofNat 64 16 = _
    rw [pcAdd]
    rfl
  have even : start.code.toNat % 2 = 0 := by have h := entry.codeAlign; omega
  have aligned0 : Sail.BitVec.access (d.cpu.pc + (16 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [dst0]
    apply pcEven_offset even
    cases loop <;> decide
  obtain ⟨e, p3, eCPU, eMem⟩ := d.branch entry row3 dPC 5 6 16 .BGEU ⟨rfl, rfl⟩ aligned0
  have ePC : e.cpu.pc = start.code + BitVec.ofNat 64 (mediumLimit loop).offset := by
    rw [eCPU, firstTaken]
    exact dst0
  have eKeep (r : Reg) : e.cpu.reg r = d.cpu.reg r := by rw [eCPU, reg_changePC]
  obtain ⟨after, rest, finalPC, finalKeep, finalMem⟩ :=
    selectWideTail entry e loop length fits ePC ((eKeep 5).trans dCount)
  have o0 : observed a.cpu (readCount loop) = Snappy.ReadLength.RISCV64.site start.code loop.header 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc]
    rfl
  have o1 : observed b.cpu (removeOne loop) = Snappy.ReadLength.RISCV64.site start.code (loop.header + 4) 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [bPC]
    rfl
  have o2 : observed c.cpu (shortLimit loop) = Snappy.ReadLength.RISCV64.site start.code (loop.header + 6) 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [cPC]
    rfl
  have o3 : observed d.cpu (shortBranch loop) = Snappy.ReadLength.RISCV64.site start.code (loop.header + 10) 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [dPC]
    rfl
  have ran : Path image start.code (wideHeaderPrefixTrace start.code loop) a.machine after.machine := by
    change Path image start.code
      (Snappy.ReadLength.RISCV64.site start.code loop.header 4 ::
       Snappy.ReadLength.RISCV64.site start.code (loop.header + 4) 2 ::
       Snappy.ReadLength.RISCV64.site start.code (loop.header + 6) 4 ::
       Snappy.ReadLength.RISCV64.site start.code (loop.header + 10) 4 ::
       wideTailTrace start.code loop) _ _
    exact .next (o0 ▸ p0) (.next (o1 ▸ p1) (.next (o2 ▸ p2) (.next (o3 ▸ p3) rest)))
  refine ⟨after, ⟨ran, finalPC, (finalKeep 5 (by decide)).trans ((eKeep 5).trans dCount), ?_,
    finalMem.trans (eMem.trans (dMem.trans (cMem.trans bMem)))⟩⟩
  intro r p5 p6
  by_cases zero : r = 0
  · subst r; rw [reg_zero, reg_zero]
  · simp only [finalKeep r p6, eKeep, dCPU, cCPU, bCPU, reg_advance, reg_put, ite_eq_right zero,
      ite_eq_right p5, ite_eq_right p6]

end Snappy.CompressBlock.RISCV64
