import SnappyProofs.CompressBlock.RISCV64ProbeLookup
import SnappyProofs.CompressBlock.RISCV64Control

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.GetUncompressedLength.RISCV64 (retireAdd containedAt)
open Snappy.ReadLength.RISCV64 (Event containsOffset)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private def multiplyOffset : Site := ⟨650, .compressed 0x0386, .C_SLLI (1, .Regidx 7)⟩
private def addTable : Site := ⟨652, .compressed 0x93ce, .C_ADD (.Regidx 7, .Regidx 19)⟩
private def updateCandidate : Site := ⟨654, .base 0x01139023, .STORE (0, .Regidx 17, .Regidx 7, 2)⟩

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl

def priorSlotTrace (start : Call) (index : Nat) : List Event :=
  [Snappy.ReadLength.RISCV64.site start.code 650 2,
   Snappy.ReadLength.RISCV64.site start.code 652 2,
   Snappy.ReadLength.RISCV64.site start.code 654 4 [⟨.write, tableSlot start index, 2⟩]]

theorem ownsPriorSlot (start : Call) (index : Nat) (past : List Event) :
    OwnsEvents (fun byte => Borrowed start byte 1) past (priorSlotTrace start index) := by
  apply OwnsEvents.noWritesNeeded
  intro event listed op found read lane fits
  simp only [priorSlotTrace, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  all_goals
    have data := read_in_data found read
    simp only [List.mem_singleton, List.not_mem_nil] at data
  subst op
  cases read

private theorem doubleIndex (index : Nat) (fits : index < 16384) :
    BitVec.ofNat 64 index <<< 1 = BitVec.ofNat 64 (2 * index) := by
  apply BitVec.eq_of_toNat_eq
  have small : index < 2 ^ 64 := by omega
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt small, Nat.mul_comm]

/-- Refresh the preceding position's slot before looking up the
end position of the match. -/
theorem refreshPriorSlot {start : Call} (entry : Entry image start) (a : Cursor start)
    {level index : Nat} (valid : level ≤ 6) (within : index < tableCapacity level)
    (pc : a.cpu.pc = start.code + 650#64)
    (hash : a.cpu.reg 7 = BitVec.ofNat 64 index) (table : a.cpu.reg 19 = start.scratch) :
    ∃ after : Cursor start, Path image start.code (priorSlotTrace start index) a.machine after.machine ∧
      after.cpu.pc = start.code + 658#64 ∧
      (∀ r, r ≠ 7 → after.cpu.reg r = a.cpu.reg r) ∧
      after.memory = writeByteList a.memory
        (storeBytes (n := 2) (tableSlot start index) ((a.cpu.reg 17).setWidth 16)) := by
  have cap := (tableCapacity_bounds valid).2
  obtain ⟨b, p0, bCPU, bMem⟩ := a.regStep entry (site := multiplyOffset) rfl pc
    (retire_C_SLLI_exact _ _ a.registers 7 1)
  have bPC : b.cpu.pc = start.code + 652#64 := by simp only [bCPU, CPU.advance, pc_put, pc, BitVec.add_assoc]; rfl
  have bIndex : b.cpu.reg 7 = BitVec.ofNat 64 (2 * index) := by
    have h : a.cpu.reg 7#5 = BitVec.ofNat 64 index := hash
    simp [bCPU, reg_put, h, doubleIndex index (by omega)]
  obtain ⟨c, p1, cCPU, cMem⟩ := b.regStep entry (site := addTable) rfl bPC (retireAdd _ _ b.registers 7 19)
  have cPC : c.cpu.pc = start.code + 654#64 := by simp only [cCPU, CPU.advance, pc_put, bPC, BitVec.add_assoc]; rfl
  have address : c.cpu.reg 7 = tableSlot start index := by
    have t : a.cpu.reg 19#5 = start.scratch := table
    rw [cCPU]
    simp only [reg_advance, reg_put, show (7 : Reg) ≠ 0 by decide, ite_true, ite_false]
    rw [bIndex]
    have fixed : b.cpu.reg 19 = start.scratch := by simpa [bCPU, reg_put] using t
    change _ + b.cpu.reg 19 = _
    rw [fixed, tableSlot, BitVec.add_comm]
  have actual : c.cpu.reg 7 + (0 : BitVec 12).signExtend 64 = tableSlot start index := by
    rw [address, show (0 : BitVec 12).signExtend 64 = 0#64 by decide, BitVec.add_zero]
  have mapped : start.scratchRegion.contains (tableSlot start index) 2 :=
    containsOffset (entry.regions start.scratchRegion (by simp))
      (by change 2 * index + 2 ≤ 32768; omega) (by decide)
  have writable : Writable start (c.cpu.reg 7 + (0 : BitVec 12).signExtend 64) 2 := by
    rw [actual]
    exact .inr (.inl mapped)
  have aligned : (tableSlot start index).toNat % 2 = 0 := by
    have strict := entry.scratchEnd
    have num : 2 * index < 2 ^ 64 := by omega
    have sum : start.scratch.toNat + 2 * index < 2 ^ 64 := by omega
    have alignment := entry.scratchAlign
    simp only [tableSlot, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt num, Nat.mod_eq_of_lt sum]
    omega
  obtain ⟨after, p2, finalCPU, finalMem⟩ := c.store16 entry (site := updateCandidate) rfl cPC 7 17 0
    ⟨rfl, rfl⟩ writable (by rwa [actual])
  have event0 : observed a.cpu multiplyOffset = Snappy.ReadLength.RISCV64.site start.code 650 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc]
    rfl
  have event1 : observed b.cpu addTable = Snappy.ReadLength.RISCV64.site start.code 652 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [bPC]
    rfl
  have event2 : observed c.cpu updateCandidate =
      Snappy.ReadLength.RISCV64.site start.code 654 4 [⟨.write, tableSlot start index, 2⟩] := by
    change Snappy.ReadLength.RISCV64.instructionFetch c.cpu.pc 4 ++
      [⟨.write, c.cpu.reg 7 + (0 : BitVec 12).signExtend 64, 2⟩] = _
    rw [cPC, actual]
    rfl
  refine ⟨after, .next (event0 ▸ p0) (.next (event1 ▸ p1) (.next (event2 ▸ p2) (.done _))),
    ?_, ?_, ?_⟩
  · simp only [finalCPU, CPU.advance, cPC, BitVec.add_assoc]
    rfl
  · intro r p7
    by_cases zero : r = (0 : Reg)
    · subst r; rw [reg_zero, reg_zero]
    · simp only [finalCPU, cCPU, bCPU, reg_advance, reg_put, ite_eq_right zero, ite_eq_right p7]
  · rw [finalMem, actual, cMem, bMem]
    simp [cCPU, bCPU, reg_put]

end Snappy.CompressBlock.RISCV64
