import SnappyProofs.CompressBlock.RISCV64HeaderWideStore

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.GetUncompressedLength.RISCV64 (containedAt)
open Snappy.ReadLength.RISCV64 (Event pcEven_offset)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

private def skipHigh (loop : LiteralLoop) : Site :=
  ⟨loop.header + 48, .compressed 0xa821, .C_J 12⟩
private def highValue (loop : LiteralLoop) : Site :=
  ⟨loop.header + 62, .base 0x0082d313, .SHIFTIOP (8, .Regidx 5, .Regidx 6, .SRLI)⟩
private def highStore (loop : LiteralLoop) : Site :=
  ⟨loop.header + 66, .base 0x006a8123, .STORE (2, .Regidx 6, .Regidx 21, 1)⟩
private def bumpWide (loop : LiteralLoop) (long : Bool) : Site :=
  ⟨loop.header + (if long then 70 else 46), .compressed (if long then 0x0a8d else 0x0a89),
    .C_ADDI ((if long then 3 else 2), .Regidx 21)⟩

private theorem finishRows (loop : LiteralLoop) :
    siteAt (skipHigh loop).offset = some (skipHigh loop) ∧
    siteAt (highValue loop).offset = some (highValue loop) ∧
    siteAt (highStore loop).offset = some (highStore loop) ∧
    siteAt (bumpWide loop true).offset = some (bumpWide loop true) ∧
    siteAt (bumpWide loop false).offset = some (bumpWide loop false) := by
  cases loop <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl
@[simp] private theorem reg_changePC (s : CPU) (pc : Addr) (r : Reg) :
    ({s with pc} : CPU).reg r = s.reg r := rfl

private theorem pcAdd (base : Addr) (offset width : Nat) :
    base + BitVec.ofNat 64 offset + BitVec.ofNat 64 width =
      base + BitVec.ofNat 64 (offset + width) := by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

def wideFinishTrace (code : Addr) (loop : LiteralLoop) (long : Bool) (dest : Addr) : List Event :=
  if long then
    [Snappy.ReadLength.RISCV64.site code (loop.header + 62) 4,
     Snappy.ReadLength.RISCV64.site code (loop.header + 66) 4 [⟨.write, dest + 2#64, 1⟩],
     Snappy.ReadLength.RISCV64.site code (loop.header + 70) 2]
  else [Snappy.ReadLength.RISCV64.site code (loop.header + 46) 2,
        Snappy.ReadLength.RISCV64.site code (loop.header + 48) 2]

def wideWidth (long : Bool) : Nat := if long then 3 else 2

def wideFinishMemory (m : Memory) (dest : Addr) (long : Bool) (minusOne : Addr) : Memory :=
  if long then m.write8 (dest + 2#64) ((minusOne >>> 8).setWidth 8) else m

theorem ownsWideFinish (start : Call) (loop : LiteralLoop) (long : Bool) (dest : Addr) (past : List Event) :
    OwnsEvents (fun a => Borrowed start a 1) past (wideFinishTrace start.code loop long dest) := by
  cases long
  · exact ownsInstructions start.code [(loop.header + 46, 2), (loop.header + 48, 2)] _ past
  · apply OwnsEvents.noWritesNeeded
    intro event member op seen read lane fits
    simp only [wideFinishTrace, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    all_goals
      have used := read_in_data seen read
      simp only [List.mem_singleton, List.not_mem_nil] at used
    subst op
    cases read

structure WideFinished (start : Call) (before after : Cursor start) (loop : LiteralLoop) (long : Bool) : Prop where
  ran : Path image start.code (wideFinishTrace start.code loop long (before.cpu.reg 21)) before.machine after.machine
  pc : after.cpu.pc = start.code + BitVec.ofNat 64 (loop.header + 72)
  dest : after.cpu.reg 21 = before.cpu.reg 21 + BitVec.ofNat 64 (wideWidth long)
  kept : ∀ r, r ≠ 6 → r ≠ 21 → after.cpu.reg r = before.cpu.reg r
  memory : after.memory = wideFinishMemory before.memory (before.cpu.reg 21) long (before.cpu.reg 5)

private theorem finishMedium {start : Call} (entry : Entry image start) (a : Cursor start) (loop : LiteralLoop)
    (pc : a.cpu.pc = start.code + BitVec.ofNat 64 (loop.header + 46)) :
    ∃ after : Cursor start, WideFinished start a after loop false := by
  obtain ⟨rowJump, _, _, _, rowBump⟩ := finishRows loop
  obtain ⟨b, first, bCPU, bMem⟩ := a.regStep entry rowBump pc (retire_C_ADDI_exact _ _ a.registers 21 2)
  have bPC : b.cpu.pc = start.code + BitVec.ofNat 64 (skipHigh loop).offset := by
    rw [bCPU, CPU.advance, pc_put, pc, pcAdd]
    rfl
  have exit : b.cpu.pc + (jumpImmediate 12).signExtend 64 = start.code + BitVec.ofNat 64 (loop.header + 72) := by
    rw [bPC]
    change _ + BitVec.ofNat 64 24 = _
    rw [pcAdd]
    rfl
  have align : Sail.BitVec.access (b.cpu.pc + (jumpImmediate 12).signExtend 64) 0 = 0#1 := by
    rw [exit]
    have even : start.code.toNat % 2 = 0 := by have h := entry.codeAlign; omega
    apply pcEven_offset even
    cases loop <;> decide
  obtain ⟨after, second, finalCPU, finalMem⟩ := b.jump entry rowJump bPC 12 ⟨rfl, rfl⟩ align
  have e0 : observed a.cpu (bumpWide loop false) = Snappy.ReadLength.RISCV64.site start.code (loop.header + 46) 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc]
    rfl
  have e1 : observed b.cpu (skipHigh loop) = Snappy.ReadLength.RISCV64.site start.code (loop.header + 48) 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [bPC]
    rfl
  have ran : Path image start.code (wideFinishTrace start.code loop false (a.cpu.reg 21)) a.machine after.machine := by
    change Path image start.code
      [Snappy.ReadLength.RISCV64.site start.code (loop.header + 46) 2,
       Snappy.ReadLength.RISCV64.site start.code (loop.header + 48) 2] _ _
    exact .next (e0 ▸ first) (.next (e1 ▸ second) (.done _))
  have kept (r : Reg) : after.cpu.reg r = b.cpu.reg r :=
    (congrArg (fun s : CPU => s.reg r) finalCPU).trans (reg_changePC _ _ _)
  refine ⟨after, ⟨ran, by rw [finalCPU]; exact exit, ?_, ?_, finalMem.trans bMem⟩⟩
  · rw [kept]
    simp [bCPU, reg_put, wideWidth]
  · intro r _ p21
    by_cases zero : r = 0
    · subst r; rw [reg_zero, reg_zero]
    · simp only [kept, bCPU, reg_advance, reg_put, ite_eq_right zero, ite_eq_right p21]

private theorem finishLong {start : Call} (entry : Entry image start) (a : Cursor start) (loop : LiteralLoop)
    (pc : a.cpu.pc = start.code + BitVec.ofNat 64 (loop.header + 62))
    (room : start.targetRegion.contains (a.cpu.reg 21) 3) :
    ∃ after : Cursor start, WideFinished start a after loop true := by
  obtain ⟨_, rowShift, rowStore, rowBump, _⟩ := finishRows loop
  have upper : RegisterRetires a.machine 4 (highValue loop).instruction
      ((a.cpu.put 6 (a.cpu.reg 5 >>> 8)).advance 4) := by
    apply retire_register_write _ _ a.registers
    exact run_SHIFTIOP _ _ (a.registers.next (a.cpu.advance 4).pc) 6 5 8 .SRLI
  obtain ⟨b, p0, bCPU, bMem⟩ := a.regStep entry rowShift pc upper
  have bPC : b.cpu.pc = start.code + BitVec.ofNat 64 (highStore loop).offset := by
    rw [bCPU, CPU.advance, pc_put, pc, pcAdd]
    rfl
  have address : b.cpu.reg 21 + (2 : BitVec 12).signExtend 64 = a.cpu.reg 21 + 2#64 := by simp [bCPU, reg_put]
  have byte : Writable start (b.cpu.reg 21 + (2 : BitVec 12).signExtend 64) 1 := by
    rw [address]
    have within := (containedAt (entry.regions start.targetRegion (by simp)) room (i := 2) (by decide)).2
    exact .inr (.inr (.inl within))
  obtain ⟨c, p1, cCPU, cMem⟩ := b.store8 entry rowStore bPC 21 6 2 ⟨rfl, rfl⟩ byte
  have cPC : c.cpu.pc = start.code + BitVec.ofNat 64 (bumpWide loop true).offset := by
    rw [cCPU, CPU.advance, bPC, pcAdd]
    rfl
  obtain ⟨after, p2, finalCPU, finalMem⟩ := c.regStep entry rowBump cPC (retire_C_ADDI_exact _ _ c.registers 21 3)
  have e0 : observed a.cpu (highValue loop) = Snappy.ReadLength.RISCV64.site start.code (loop.header + 62) 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc]
    rfl
  have e1 : observed b.cpu (highStore loop) = Snappy.ReadLength.RISCV64.site start.code (loop.header + 66) 4
      [⟨.write, a.cpu.reg 21 + 2#64, 1⟩] := by
    change Snappy.ReadLength.RISCV64.instructionFetch b.cpu.pc 4 ++
      [⟨.write, b.cpu.reg 21 + (2 : BitVec 12).signExtend 64, 1⟩] = _
    rw [bPC, address]
    rfl
  have e2 : observed c.cpu (bumpWide loop true) = Snappy.ReadLength.RISCV64.site start.code (loop.header + 70) 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [cPC]
    rfl
  have ran : Path image start.code (wideFinishTrace start.code loop true (a.cpu.reg 21)) a.machine after.machine := by
    change Path image start.code
      [Snappy.ReadLength.RISCV64.site start.code (loop.header + 62) 4,
       Snappy.ReadLength.RISCV64.site start.code (loop.header + 66) 4 [⟨.write, a.cpu.reg 21 + 2#64, 1⟩],
       Snappy.ReadLength.RISCV64.site start.code (loop.header + 70) 2] _ _
    exact .next (e0 ▸ p0) (.next (e1 ▸ p1) (.next (e2 ▸ p2) (.done _)))
  refine ⟨after, ⟨ran, ?_, ?_, ?_, ?_⟩⟩
  · rw [finalCPU, CPU.advance, pc_put, cPC, pcAdd]
    rfl
  · simp [finalCPU, cCPU, bCPU, reg_put, wideWidth]
  · intro r p6 p21
    by_cases zero : r = 0
    · subst r; rw [reg_zero, reg_zero]
    · simp only [finalCPU, cCPU, bCPU, reg_advance, reg_put, ite_eq_right zero, ite_eq_right p6, ite_eq_right p21]
  · rw [finalMem, cMem, address, bMem]
    simp [bCPU, reg_put, wideFinishMemory]

theorem finishWideHeader {start : Call} (entry : Entry image start) (a : Cursor start) (loop : LiteralLoop)
    (long : Bool) (pc : a.cpu.pc = start.code + BitVec.ofNat 64 (wideTagOffset loop long + 12))
    (room : start.targetRegion.contains (a.cpu.reg 21) (wideWidth long)) :
    ∃ after : Cursor start, WideFinished start a after loop long := by
  cases long
  · exact finishMedium entry a loop pc
  · exact finishLong entry a loop pc room

end Snappy.CompressBlock.RISCV64
