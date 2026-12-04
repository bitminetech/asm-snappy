import SnappyProofs.CompressBlock.RISCV64HeaderWideFinish

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

private def countPayload (loop : LiteralLoop) : Site :=
  ⟨loop.header + 72, .compressed 0x0285, .C_ADDI (1, .Regidx 5)⟩
private def payloadStart (loop : LiteralLoop) : Site :=
  ⟨loop.header + 74, .base 0x01848333, .RTYPE (.Regidx 24, .Regidx 9, .Regidx 6, .ADD)⟩

private theorem payloadRows (loop : LiteralLoop) :
    siteAt (countPayload loop).offset = some (countPayload loop) ∧
    siteAt (payloadStart loop).offset = some (payloadStart loop) := by
  cases loop <;> exact ⟨rfl, rfl⟩

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl

private theorem pcAdd (base : Addr) (offset width : Nat) :
    base + BitVec.ofNat 64 offset + BitVec.ofNat 64 width =
      base + BitVec.ofNat 64 (offset + width) := by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

def payloadSetupTrace (code : Addr) (loop : LiteralLoop) : List Event :=
  [Snappy.ReadLength.RISCV64.site code (loop.header + 72) 2,
   Snappy.ReadLength.RISCV64.site code (loop.header + 74) 4]

/-- Prepare the source cursor and restore the original literal byte count. -/
theorem setupPayload {start : Call} (entry : Entry image start) (a : Cursor start)
    (loop : LiteralLoop) (pc : a.cpu.pc = start.code + BitVec.ofNat 64 (loop.header + 72)) :
    ∃ after : Cursor start, Path image start.code (payloadSetupTrace start.code loop) a.machine after.machine ∧
      after.cpu.pc = start.code + BitVec.ofNat 64 loop.offset ∧
      after.cpu.reg 5 = a.cpu.reg 5 + 1#64 ∧ after.cpu.reg 6 = a.cpu.reg 9 + a.cpu.reg 24 ∧
      (∀ r, r ≠ 5 → r ≠ 6 → after.cpu.reg r = a.cpu.reg r) ∧ after.memory = a.memory := by
  obtain ⟨row0, row1⟩ := payloadRows loop
  obtain ⟨b, p0, bCPU, bMem⟩ := a.regStep entry row0 pc (retire_C_ADDI_exact _ _ a.registers 5 1)
  have bPC : b.cpu.pc = start.code + BitVec.ofNat 64 (payloadStart loop).offset := by
    rw [bCPU, CPU.advance, pc_put, pc, pcAdd]
    rfl
  have active : RegisterRetires b.machine 4 (payloadStart loop).instruction
      ((b.cpu.put 6 (b.cpu.reg 9 + b.cpu.reg 24)).advance 4) := by
    apply retire_register_write _ _ b.registers
    exact run_RTYPE _ _ (b.registers.next (b.cpu.advance 4).pc) 6 9 24 .ADD
  obtain ⟨after, p1, finalCPU, finalMem⟩ := b.regStep entry row1 bPC active
  have e0 : observed a.cpu (countPayload loop) = Snappy.ReadLength.RISCV64.site start.code (loop.header + 72) 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc]
    rfl
  have e1 : observed b.cpu (payloadStart loop) = Snappy.ReadLength.RISCV64.site start.code (loop.header + 74) 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [bPC]
    rfl
  refine ⟨after, .next (e0 ▸ p0) (.next (e1 ▸ p1) (.done _)), ?_, ?_, ?_, ?_, finalMem.trans bMem⟩
  · rw [finalCPU, CPU.advance, pc_put, bPC, pcAdd]
    cases loop <;> rfl
  · simp [finalCPU, bCPU, reg_put]
  · simp [finalCPU, bCPU, reg_put]
  · intro r p5 p6
    by_cases zero : r = 0
    · subst r; rw [reg_zero, reg_zero]
    · simp only [finalCPU, bCPU, reg_advance, reg_put, ite_eq_right zero, ite_eq_right p5, ite_eq_right p6]

def wideHeaderTrace (code : Addr) (loop : LiteralLoop) (long : Bool) (dest : Addr) : List Event :=
  wideHeaderPrefixTrace code loop ++
    (wideStoreTrace code loop long dest ++ (wideFinishTrace code loop long dest ++ payloadSetupTrace code loop))

def wideHeaderMemory (m : Memory) (dest : Addr) (long : Bool) (length : Nat) : Memory :=
  let count := BitVec.ofNat 64 (length - 1)
  wideFinishMemory (wideStoreMemory m dest long count) dest long count

structure WideHeader (start : Call) (before after : Cursor start) (loop : LiteralLoop) (long : Bool)
    (length : Nat) : Prop where
  ran : Path image start.code (wideHeaderTrace start.code loop long (before.cpu.reg 21)) before.machine after.machine
  pc : after.cpu.pc = start.code + BitVec.ofNat 64 loop.offset
  remaining : after.cpu.reg 5 = BitVec.ofNat 64 length
  source : after.cpu.reg 6 = before.cpu.reg 9 + before.cpu.reg 24
  dest : after.cpu.reg 21 = before.cpu.reg 21 + BitVec.ofNat 64 (wideWidth long)
  keeps : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 21 → after.cpu.reg r = before.cpu.reg r
  memory : after.memory = wideHeaderMemory before.memory (before.cpu.reg 21) long length

theorem ownsWideHeader (start : Call) (loop : LiteralLoop) (long : Bool) (dest : Addr) (past : List Event) :
    OwnsEvents (fun a => Borrowed start a 1) past (wideHeaderTrace start.code loop long dest) := by
  unfold wideHeaderTrace
  apply OwnsEvents.append (ownsWideHeaderPrefix start loop past)
  apply OwnsEvents.append (ownsWideStore start loop long dest _)
  apply OwnsEvents.append (ownsWideFinish start loop long dest _)
  exact ownsInstructions start.code [(loop.header + 72, 2), (loop.header + 74, 4)] _ _

theorem emitWideHeader {start : Call} (entry : Entry image start) (a : Cursor start) (loop : LiteralLoop)
    (length : Nat) (large : 60 < length) (fits : length ≤ 65536)
    (pc : a.cpu.pc = start.code + BitVec.ofNat 64 loop.header)
    (interval : a.cpu.reg 25 - a.cpu.reg 24 = BitVec.ofNat 64 length)
    (room : start.targetRegion.contains (a.cpu.reg 21) (wideWidth (decide (256 < length)))) :
    ∃ after : Cursor start, WideHeader start a after loop (decide (256 < length)) length := by
  let long : Bool := decide (256 < length)
  obtain ⟨b, selected⟩ := selectWideHeader entry a loop length large fits pc interval
  have bPC : b.cpu.pc = start.code + BitVec.ofNat 64 (wideTagOffset loop long) := by
    rw [selected.pc]
    by_cases short : length ≤ 256 <;> simp [wideTagOffset, long, short, show (256 < length) ↔ ¬length ≤ 256 by omega]
  have bOut := selected.kept 21 (by decide) (by decide)
  have enough : start.targetRegion.contains (b.cpu.reg 21) 2 := by
    rw [bOut]
    have bytes : 2 ≤ wideWidth long := by cases long <;> decide
    change start.targetRegion.contains (a.cpu.reg 21) (wideWidth long) at room
    unfold Snappy.ReadLength.RISCV64.Region.contains at room ⊢
    omega
  obtain ⟨c, stored, cPC, cKeep, cMem⟩ := storeWideHeader entry b loop long bPC enough
  have cOut := (cKeep 21 (by decide)).trans bOut
  have cRoom : start.targetRegion.contains (c.cpu.reg 21) (wideWidth long) := by rw [cOut]; exact room
  obtain ⟨d, finished⟩ := finishWideHeader entry c loop long cPC cRoom
  obtain ⟨after, tail, pos, remaining, source, saved, finalMem⟩ := setupPayload entry d loop finished.pc
  have storedTrace : Path image start.code (wideStoreTrace start.code loop long (a.cpu.reg 21)) b.machine c.machine := by
    rwa [bOut] at stored
  have finishedTrace : Path image start.code (wideFinishTrace start.code loop long (a.cpu.reg 21)) c.machine d.machine := by
    have ran := finished.ran
    rwa [cOut] at ran
  have keep (r : Reg) (p5 : r ≠ 5) (p6 : r ≠ 6) (p21 : r ≠ 21) : d.cpu.reg r = a.cpu.reg r :=
    (finished.kept r p6 p21).trans ((cKeep r p6).trans (selected.kept r p5 p6))
  have cCount := (cKeep 5 (by decide)).trans selected.count
  refine ⟨after, ⟨Path.append selected.ran (Path.append storedTrace (Path.append finishedTrace tail)),
    pos, ?_, ?_, ?_, fun r p5 p6 p21 => (saved r p5 p6).trans (keep r p5 p6 p21), ?_⟩⟩
  · rw [remaining, finished.kept 5 (by decide) (by decide), cCount]
    change BitVec.ofNat 64 (length - 1) + BitVec.ofNat 64 1 = _
    rw [BitVec.ofNat_add_ofNat, Nat.sub_add_cancel (by omega)]
  · rw [source, keep 9 (by decide) (by decide) (by decide), keep 24 (by decide) (by decide) (by decide)]
  · rw [saved 21 (by decide) (by decide), finished.dest, cOut]
  · rw [finalMem, finished.memory, cMem, selected.memory, cOut, bOut, cCount, selected.count]
    rfl

end Snappy.CompressBlock.RISCV64
