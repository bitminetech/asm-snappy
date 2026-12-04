import SnappyProofs.CompressBlock.RISCV64ProbeLookup
import SnappyProofs.CompressBlock.RISCV64Control

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.GetUncompressedLength.RISCV64 (retireAdd containedAt)
open Snappy.ReadLength.RISCV64 (Event containsOffset)
open Snappy.UncompressBlock.RISCV64 (Covers OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private def multiplyOffset : Site := ⟨704, .compressed 0x0386, .C_SLLI (1, .Regidx 7)⟩
private def addTable : Site := ⟨706, .compressed 0x93ce, .C_ADD (.Regidx 7, .Regidx 19)⟩
private def readCandidate : Site := ⟨708, .base 0x0003d783, .LOAD (0, .Regidx 7, .Regidx 15, true, 2)⟩
private def updateCandidate : Site := ⟨712, .base 0x01939023, .STORE (0, .Regidx 25, .Regidx 7, 2)⟩

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl

def refreshSlotTrace (start : Call) (index : Nat) : List Event :=
  [Snappy.ReadLength.RISCV64.site start.code 704 2,
    Snappy.ReadLength.RISCV64.site start.code 706 2,
    Snappy.ReadLength.RISCV64.site start.code 708 4 [⟨.read, tableSlot start index, 2⟩],
    Snappy.ReadLength.RISCV64.site start.code 712 4 [⟨.write, tableSlot start index, 2⟩]]

theorem ownsRefreshSlot {start : Call} (level index : Nat) (bound : index < tableCapacity level)
    (past : List Event) (cleared : ∀ i < 2 * tableCapacity level, Covers past (start.scratch + BitVec.ofNat 64 i)) :
    OwnsEvents (fun byte => Borrowed start byte 1) past (refreshSlotTrace start index) := by
  apply owns_of_acquired
  intro event member op used read i width
  simp only [refreshSlotTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  all_goals
    have lane := read_in_data used read
    simp only [List.mem_singleton, List.not_mem_nil] at lane
  · subst op
    apply Or.inr
    change i < 2 at width
    change Covers past (tableSlot start index + BitVec.ofNat 64 i)
    rw [tableSlot, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact cleared _ (by omega)
  · subst op
    contradiction

private theorem doubleIndex (index : Nat) (fits : index < 16384) :
    BitVec.ofNat 64 index <<< 1 = BitVec.ofNat 64 (2 * index) := by
  apply BitVec.eq_of_toNat_eq
  have small : index < 2 ^ 64 := by omega
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt small, Nat.mul_comm]

/-- Read the previous halfword in the selected table slot and replace it
with the current source position. The exact event order exposes the
read before the store, so the caller uses the earlier clear as its grant. -/
theorem refreshSlot {start : Call} (entry : Entry image start) (a : Cursor start)
    {level index : Nat} (valid : level ≤ 6) (within : index < tableCapacity level)
    (pc : a.cpu.pc = start.code + 704#64)
    (hash : a.cpu.reg 7 = BitVec.ofNat 64 index) (table : a.cpu.reg 19 = start.scratch) :
    ∃ after : Cursor start, Path image start.code (refreshSlotTrace start index) a.machine after.machine ∧
      after.cpu.pc = start.code + 716#64 ∧
      after.cpu.reg 15 = (a.memory.read16 (tableSlot start index)).zeroExtend 64 ∧
      (∀ r, r ≠ 7 → r ≠ 15 → after.cpu.reg r = a.cpu.reg r) ∧
      after.memory = writeByteList a.memory
        (storeBytes (n := 2) (tableSlot start index) ((a.cpu.reg 25).setWidth 16)) := by
  have cap := (tableCapacity_bounds valid).2
  obtain ⟨b, p0, bCPU, bMem⟩ := a.regStep entry (site := multiplyOffset) rfl pc
    (retire_C_SLLI_exact _ _ a.registers 7 1)
  have bPC : b.cpu.pc = start.code + 706#64 := by simp only [bCPU, CPU.advance, pc_put, pc, BitVec.add_assoc]; rfl
  have bIndex : b.cpu.reg 7 = BitVec.ofNat 64 (2 * index) := by
    have h : a.cpu.reg 7#5 = BitVec.ofNat 64 index := hash
    simp [bCPU, reg_put, h, doubleIndex index (by omega)]
  obtain ⟨c, p1, cCPU, cMem⟩ := b.regStep entry (site := addTable) rfl bPC (retireAdd _ _ b.registers 7 19)
  have cPC : c.cpu.pc = start.code + 708#64 := by simp only [cCPU, CPU.advance, pc_put, bPC, BitVec.add_assoc]; rfl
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
  have readable : Readable start (c.cpu.reg 7 + (0 : BitVec 12).signExtend 64) 2 := by
    rw [actual]
    exact .inr (.inl mapped)
  have aligned : (tableSlot start index).toNat % 2 = 0 := by
    have strict := entry.scratchEnd
    have num : 2 * index < 2 ^ 64 := by omega
    have sum : start.scratch.toNat + 2 * index < 2 ^ 64 := by omega
    have alignment := entry.scratchAlign
    simp only [tableSlot, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt num, Nat.mod_eq_of_lt sum]
    omega
  obtain ⟨d, p2, dCPU, dMem⟩ := c.load16 entry (site := readCandidate) rfl cPC 7 15 0
    ⟨rfl, rfl⟩ readable (by rwa [actual])
  have dPC : d.cpu.pc = start.code + 712#64 := by simp only [dCPU, CPU.advance, pc_put, cPC, BitVec.add_assoc]; rfl
  have still : d.cpu.reg 7 + (0 : BitVec 12).signExtend 64 = tableSlot start index := by
    simpa [dCPU, reg_put] using actual
  have writable : Writable start (d.cpu.reg 7 + (0 : BitVec 12).signExtend 64) 2 := by
    rw [still]
    exact .inr (.inl mapped)
  obtain ⟨after, p3, finalCPU, finalMem⟩ := d.store16 entry (site := updateCandidate) rfl dPC 7 25 0
    ⟨rfl, rfl⟩ writable (by rwa [still])
  have event0 : observed a.cpu multiplyOffset = Snappy.ReadLength.RISCV64.site start.code 704 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc]
    rfl
  have event1 : observed b.cpu addTable = Snappy.ReadLength.RISCV64.site start.code 706 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [bPC]
    rfl
  have event2 : observed c.cpu readCandidate =
      Snappy.ReadLength.RISCV64.site start.code 708 4 [⟨.read, tableSlot start index, 2⟩] := by
    change Snappy.ReadLength.RISCV64.instructionFetch c.cpu.pc 4 ++
      [⟨.read, c.cpu.reg 7 + (0 : BitVec 12).signExtend 64, 2⟩] = _
    rw [cPC, actual]
    rfl
  have event3 : observed d.cpu updateCandidate =
      Snappy.ReadLength.RISCV64.site start.code 712 4 [⟨.write, tableSlot start index, 2⟩] := by
    change Snappy.ReadLength.RISCV64.instructionFetch d.cpu.pc 4 ++
      [⟨.write, d.cpu.reg 7 + (0 : BitVec 12).signExtend 64, 2⟩] = _
    rw [dPC, still]
    rfl
  refine ⟨after, .next (event0 ▸ p0) (.next (event1 ▸ p1) (.next (event2 ▸ p2) (.next (event3 ▸ p3) (.done _)))),
    ?_, ?_, ?_, ?_⟩
  · simp only [finalCPU, CPU.advance, dPC, BitVec.add_assoc]
    rfl
  · have register : c.cpu.reg 7#5 = tableSlot start index := address
    simp [finalCPU, dCPU, reg_put, register, cMem, bMem]
  · intro r p7 p15
    by_cases zero : r = (0 : Reg)
    · subst r; rw [reg_zero, reg_zero]
    · simp only [finalCPU, dCPU, cCPU, bCPU, reg_advance, reg_put, ite_eq_right zero, ite_eq_right p7, ite_eq_right p15]
  · rw [finalMem, still, dMem, cMem, bMem]
    simp [dCPU, cCPU, bCPU, reg_put]

end Snappy.CompressBlock.RISCV64
