import SnappyProofs.CompressBlock.RISCV64HeaderWidePrefix

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.GetUncompressedLength.RISCV64 (containedAt)
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def wideTagOffset (loop : LiteralLoop) (long : Bool) : Nat := loop.header + if long then 50 else 34
def wideTag (long : Bool) : BitVec 12 := if long then 244 else 240

private def prepareWideTag (loop : LiteralLoop) (long : Bool) : Site :=
  ⟨wideTagOffset loop long, .base (if long then 0x0f400313 else 0x0f000313),
    .ITYPE (wideTag long, .Regidx 0, .Regidx 6, .ADDI)⟩
private def storeWideTag (loop : LiteralLoop) (long : Bool) : Site :=
  ⟨wideTagOffset loop long + 4, .base 0x006a8023, .STORE (0, .Regidx 6, .Regidx 21, 1)⟩
private def writeLowCount (loop : LiteralLoop) (long : Bool) : Site :=
  ⟨wideTagOffset loop long + 8, .base 0x005a80a3, .STORE (1, .Regidx 5, .Regidx 21, 1)⟩

private theorem wideStoreRows (loop : LiteralLoop) (long : Bool) :
    siteAt (prepareWideTag loop long).offset = some (prepareWideTag loop long) ∧
    siteAt (storeWideTag loop long).offset = some (storeWideTag loop long) ∧
    siteAt (writeLowCount loop long).offset = some (writeLowCount loop long) := by
  cases loop <;> cases long <;> exact ⟨rfl, rfl, rfl⟩

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl

private theorem pcAdd (base : Addr) (offset width : Nat) :
    base + BitVec.ofNat 64 offset + BitVec.ofNat 64 width =
      base + BitVec.ofNat 64 (offset + width) := by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

def wideStoreTrace (code : Addr) (loop : LiteralLoop) (long : Bool) (dest : Addr) : List Event :=
  [Snappy.ReadLength.RISCV64.site code (wideTagOffset loop long) 4,
   Snappy.ReadLength.RISCV64.site code (wideTagOffset loop long + 4) 4 [⟨.write, dest, 1⟩],
   Snappy.ReadLength.RISCV64.site code (wideTagOffset loop long + 8) 4 [⟨.write, dest + 1#64, 1⟩]]

def wideStoreMemory (m : Memory) (dest : Addr) (long : Bool) (minusOne : Addr) : Memory :=
  (m.write8 dest ((wideTag long).setWidth 8)).write8 (dest + 1#64) (minusOne.setWidth 8)

theorem ownsWideStore (start : Call) (loop : LiteralLoop) (long : Bool) (dest : Addr) (past : List Event) :
    OwnsEvents (fun a => Borrowed start a 1) past (wideStoreTrace start.code loop long dest) := by
  apply OwnsEvents.noWritesNeeded
  intro event member op seen read lane fits
  simp only [wideStoreTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  all_goals
    have data := read_in_data seen read
    simp only [List.mem_singleton, List.not_mem_nil] at data
  all_goals subst op; cases read

/-- Write the wide literal tag and its low length byte. Both cases
store the same lanes and leave the length and output registers live. -/
theorem storeWideHeader {start : Call} (entry : Entry image start) (a : Cursor start)
    (loop : LiteralLoop) (long : Bool) (pc : a.cpu.pc = start.code + BitVec.ofNat 64 (wideTagOffset loop long))
    (room : start.targetRegion.contains (a.cpu.reg 21) 2) :
    ∃ after : Cursor start, Path image start.code (wideStoreTrace start.code loop long (a.cpu.reg 21)) a.machine after.machine ∧
      after.cpu.pc = start.code + BitVec.ofNat 64 (wideTagOffset loop long + 12) ∧
      (∀ r, r ≠ 6 → after.cpu.reg r = a.cpu.reg r) ∧
      after.memory = wideStoreMemory a.memory (a.cpu.reg 21) long (a.cpu.reg 5) := by
  obtain ⟨row0, row1, row2⟩ := wideStoreRows loop long
  obtain ⟨b, p0, bCPU, bMem⟩ := a.regStep entry row0 pc (retireImmediateConstant a 6 (wideTag long))
  have bPC : b.cpu.pc = start.code + BitVec.ofNat 64 (storeWideTag loop long).offset := by
    rw [bCPU, CPU.advance, pc_put, pc, pcAdd]
    rfl
  have target : start.targetRegion.valid := entry.regions start.targetRegion (by simp)
  have at0 : b.cpu.reg 21 + (0 : BitVec 12).signExtend 64 = a.cpu.reg 21 := by simp [bCPU, reg_put]
  have byte0 : Writable start (b.cpu.reg 21 + (0 : BitVec 12).signExtend 64) 1 := by
    rw [at0]
    have within := (containedAt target room (i := 0) (by decide)).2
    exact .inr (.inr (.inl (by simpa only [BitVec.add_zero] using within)))
  obtain ⟨c, p1, cCPU, cMem⟩ := b.store8 entry row1 bPC 21 6 0 ⟨rfl, rfl⟩ byte0
  have cPC : c.cpu.pc = start.code + BitVec.ofNat 64 (writeLowCount loop long).offset := by
    rw [cCPU, CPU.advance, bPC, pcAdd]
    rfl
  have at1 : c.cpu.reg 21 + (1 : BitVec 12).signExtend 64 = a.cpu.reg 21 + 1#64 := by simp [cCPU, bCPU, reg_put]
  have byte1 : Writable start (c.cpu.reg 21 + (1 : BitVec 12).signExtend 64) 1 := by
    rw [at1]
    exact .inr (.inr (.inl (containedAt target room (i := 1) (by decide)).2))
  obtain ⟨after, p2, finalCPU, finalMem⟩ := c.store8 entry row2 cPC 21 5 1 ⟨rfl, rfl⟩ byte1
  have e0 : observed a.cpu (prepareWideTag loop long) =
      Snappy.ReadLength.RISCV64.site start.code (wideTagOffset loop long) 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc]
    rfl
  have e1 : observed b.cpu (storeWideTag loop long) =
      Snappy.ReadLength.RISCV64.site start.code (wideTagOffset loop long + 4) 4 [⟨.write, a.cpu.reg 21, 1⟩] := by
    change Snappy.ReadLength.RISCV64.instructionFetch b.cpu.pc 4 ++
      [⟨.write, b.cpu.reg 21 + (0 : BitVec 12).signExtend 64, 1⟩] = _
    rw [bPC, at0]
    rfl
  have e2 : observed c.cpu (writeLowCount loop long) =
      Snappy.ReadLength.RISCV64.site start.code (wideTagOffset loop long + 8) 4 [⟨.write, a.cpu.reg 21 + 1#64, 1⟩] := by
    change Snappy.ReadLength.RISCV64.instructionFetch c.cpu.pc 4 ++
      [⟨.write, c.cpu.reg 21 + (1 : BitVec 12).signExtend 64, 1⟩] = _
    rw [cPC, at1]
    rfl
  refine ⟨after, .next (e0 ▸ p0) (.next (e1 ▸ p1) (.next (e2 ▸ p2) (.done _))), ?_, ?_, ?_⟩
  · rw [finalCPU, CPU.advance, cPC, pcAdd]
    rfl
  · intro r other
    by_cases zero : r = 0
    · subst r; rw [reg_zero, reg_zero]
    · simp only [finalCPU, cCPU, bCPU, reg_advance, reg_put, ite_eq_right zero, ite_eq_right other]
  · rw [finalMem, cMem, bMem, at1, at0]
    have count : c.cpu.reg 5 = a.cpu.reg 5 := by simp [cCPU, bCPU, reg_put]
    have tag : b.cpu.reg 6 = (wideTag long).signExtend 64 := by simp [bCPU, reg_put]
    rw [count, tag]
    cases long <;> rfl

end Snappy.CompressBlock.RISCV64
