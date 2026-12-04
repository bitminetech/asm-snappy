import SnappyProofs.CompressBlock.RISCV64RefreshWindow
import SnappyProofs.CompressBlock.RISCV64Restart

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event pcEven_offset)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private def advanceMatchEnd : Site := ⟨808, .compressed 0x0c85, .C_ADDI (1, .Regidx 25)⟩
private def returnToSearch : Site := ⟨810, .compressed 0xb39d, .C_J (-333)⟩
private theorem endRow : siteAt advanceMatchEnd.offset = some advanceMatchEnd := rfl
private theorem returnRow : siteAt returnToSearch.offset = some returnToSearch := rfl

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl
@[simp] private theorem reg_changePC (s : CPU) (pc : Addr) (r : Reg) :
    ({s with pc} : CPU).reg r = s.reg r := rfl

private def retryJumpTrace (code : Addr) : List Event :=
  [Snappy.ReadLength.RISCV64.site code 808 2, Snappy.ReadLength.RISCV64.site code 810 2]

def retryTrace (start : Call) (ending : Nat) : List Event :=
  refreshIndexTrace start.code .retry ++ (refreshHashTrace start .retry (ending + 1) ++
    (retryJumpTrace start.code ++ restartTrace start.code))

private theorem retryJump {start : Call} (entry : Entry image start) (a : Cursor start)
    (pc : a.cpu.pc = start.code + 808#64) :
    ∃ after : Cursor start, Path image start.code (retryJumpTrace start.code) a.machine after.machine ∧
      after.cpu.pc = start.code + 144#64 ∧ after.cpu.reg 25 = a.cpu.reg 25 + 1#64 ∧
      (∀ r, r ≠ 25 → after.cpu.reg r = a.cpu.reg r) ∧ after.memory = a.memory := by
  obtain ⟨b, p0, bCPU, bMem⟩ := a.regStep entry endRow pc (retire_C_ADDI_exact _ _ a.registers 25 1)
  have bPC : b.cpu.pc = start.code + 810#64 := by
    simp only [bCPU, CPU.advance, pc_put, pc, BitVec.add_assoc]
    rfl
  have target : b.cpu.pc + (jumpImmediate (-333)).signExtend 64 = start.code + 144#64 := by
    rw [bPC]
    change start.code + 810#64 + (-666#64) = _
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (b.cpu.pc + (jumpImmediate (-333)).signExtend 64) 0 = 0#1 := by
    rw [target]
    have even : start.code.toNat % 2 = 0 := by have h := entry.codeAlign; omega
    exact pcEven_offset even (by decide)
  obtain ⟨after, p1, finalCPU, finalMem⟩ := b.jump entry returnRow bPC (-333) ⟨rfl, rfl⟩ aligned
  have e0 : observed a.cpu advanceMatchEnd = Snappy.ReadLength.RISCV64.site start.code 808 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc]; rfl
  have e1 : observed b.cpu returnToSearch = Snappy.ReadLength.RISCV64.site start.code 810 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [bPC]; rfl
  have kept (r : Reg) : after.cpu.reg r = b.cpu.reg r :=
    (congrArg (fun s : CPU => s.reg r) finalCPU).trans (reg_changePC _ _ _)
  refine ⟨after, .next (e0 ▸ p0) (.next (e1 ▸ p1) (.done _)), by rw [finalCPU]; exact target,
    ?_, ?_, finalMem.trans bMem⟩
  · simp [kept, bCPU, reg_put]
  · intro r p25
    by_cases zero : r = 0
    · subst r; rw [reg_zero, reg_zero]
    · simp only [kept, bCPU, reg_advance, reg_put, ite_eq_right zero, ite_eq_right p25]

def retryIndex (start : Call) (level ending : Nat) : Nat :=
  (hashValue (wordAt start (ending + 1)) level).toNat

def RetryKeeps (r : Reg) : Prop :=
  r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 13 ∧ r ≠ 14 ∧ r ≠ 17 ∧ r ≠ 25 ∧ r ≠ 26

structure Retried (start : Call) (before after : Cursor start) (level ending : Nat) : Prop where
  ran : Path image start.code (retryTrace start ending) before.machine after.machine
  ready : SearchReady start after level (ending + 1) 32 (retryIndex start level ending)
  kept : ∀ r, RetryKeeps r → after.cpu.reg r = before.cpu.reg r
  memory : after.memory = before.memory
  owns : ∀ past, OwnsEvents (fun a => Borrowed start a 1) past (retryTrace start ending)

/-- A failed adjacent comparison hashes the following source window
and restarts the actual skip loop one position after the pending literal. -/
theorem retrySearch {start : Call} (entry : Entry image start) (a : Cursor start)
    (level ending : Nat) (bound : level ≤ 6) (positive : 0 < ending) (within : ending + 5 ≤ start.input.length)
    (pc : a.cpu.pc = start.code + 758#64) (endpoint : a.cpu.reg 25 = BitVec.ofNat 64 ending)
    (fixed : SearchFixed start a level) (table : ValidTable start a.memory level (ending + 1)) :
    ∃ after : Cursor start, Retried start a after level ending := by
  obtain ⟨b, p0, bPC, bIndex, bKeep, bMem⟩ := refreshIndex entry a .retry ending positive pc endpoint
  obtain ⟨c, hashed⟩ := refreshWindow entry b .retry (ending + 1) level bound (by omega) bPC
    ((bKeep 9 (by decide)).trans fixed.source) bIndex
    ((bKeep 27 (by decide)).trans fixed.multiplier) ((bKeep 22 (by decide)).trans fixed.shift)
  obtain ⟨d, p2, dPC, next, dKeep, dMem⟩ := retryJump entry c hashed.pc
  obtain ⟨after, p3, finalPC, skip, nextProbe, finalKeep, finalMem⟩ := restartProbe entry d dPC
  have memory := finalMem.trans (dMem.trans (hashed.memory.trans bMem))
  have kept (r : Reg) (preserved : RetryKeeps r) : after.cpu.reg r = a.cpu.reg r := by
    obtain ⟨p5, p6, p7, p13, p14, p17, p25, p26⟩ := preserved
    exact (finalKeep r p13 p14).trans ((dKeep r p25).trans
      ((hashed.keeps r p5 p6 p7 p26).trans (bKeep r p17)))
  have readyFixed : SearchFixed start after level :=
    ⟨(kept 9 (by unfold RetryKeeps; decide)).trans fixed.source,
     (kept 19 (by unfold RetryKeeps; decide)).trans fixed.table,
     (kept 22 (by unfold RetryKeeps; decide)).trans fixed.shift,
     (kept 23 (by unfold RetryKeeps; decide)).trans fixed.guard,
     (kept 27 (by unfold RetryKeeps; decide)).trans fixed.multiplier⟩
  have oldEnd : c.cpu.reg 25 = BitVec.ofNat 64 ending :=
    (hashed.keeps 25 (by decide) (by decide) (by decide) (by decide)).trans ((bKeep 25 (by decide)).trans endpoint)
  have nextReg : after.cpu.reg 14 = BitVec.ofNat 64 (ending + 1) := by
    rw [nextProbe, next, oldEnd]
    exact BitVec.ofNat_add_ofNat _ _
  have hashedNext : after.cpu.reg 26 = BitVec.ofNat 64 (retryIndex start level ending) := by
    rw [finalKeep 26 (by decide) (by decide), dKeep 26 (by decide)]
    change c.cpu.reg RefreshHash.retry.slot.output = _
    rw [hashed.hash]
    simp [retryIndex]
  have nextTable : ValidTable start after.memory level (ending + 1) := by rw [memory]; exact table
  refine ⟨after, ⟨Path.append p0 (Path.append hashed.ran (Path.append p2 p3)),
    ⟨finalPC, readyFixed, nextReg, skip, hashedNext, hashFits _ bound, by omega,
      SearchCursor.start (by omega), nextTable⟩, kept, memory, ?_⟩⟩
  intro past
  exact (ownsInstructions start.code [(758, 4)] _ past).append ((hashed.owns _).append
    ((ownsInstructions start.code [(808, 2), (810, 2)] _ _).append
      (ownsInstructions start.code [(144, 4), (148, 2)] _ _)))

end Snappy.CompressBlock.RISCV64
