import SnappyProofs.CompressBlock.RISCV64Setup
import SnappyProofs.CompressBlock.RISCV64Stores

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Access Event containsOffset pcEven_offset)
open Snappy.UncompressBlock.RISCV64 (Covers OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl

private def clearStore : Site := ⟨72, .base 0x0002b023, .STORE (0, .Regidx 0, .Regidx 5, 8)⟩
private def clearAdvance : Site := ⟨76, .compressed 0x02a1, .C_ADDI (8, .Regidx 5)⟩
private def clearControl : Site := ⟨78, .base 0xfe72ede3, .BTYPE (-6, .Regidx 7, .Regidx 5, .BLTU)⟩

def tableWord (start : Call) (row : Nat) : Addr := start.scratch + BitVec.ofNat 64 (8 * row)

def clearEvents (start : Call) (row : Nat) : List Event :=
  [Snappy.ReadLength.RISCV64.site start.code 72 4 [⟨.write, tableWord start row, 8⟩],
    Snappy.ReadLength.RISCV64.site start.code 76 2,
    Snappy.ReadLength.RISCV64.site start.code 78 4]

theorem scratchOffsetNat {start : Call} (entry : Entry image start) {offset : Nat} (fits : offset ≤ 32768) :
    (start.scratch + BitVec.ofNat 64 offset).toNat = start.scratch.toNat + offset := by
  have bound := entry.scratchEnd
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64), Nat.mod_eq_of_lt (by omega : start.scratch.toNat + offset < 2 ^ 64)]

private theorem tableWord_next (start : Call) (row : Nat) :
    tableWord start row + 8#64 = tableWord start (row + 1) := by
  change (start.scratch + BitVec.ofNat 64 (8 * row)) + BitVec.ofNat 64 8 =
    start.scratch + BitVec.ofNat 64 (8 * (row + 1))
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.mul_add, Nat.mul_one]

private theorem clearEvents_covered (start : Call) (row lane : Nat) (fits : lane < 8) :
    Covers (clearEvents start row) (tableWord start row + BitVec.ofNat 64 lane) := by
  let event := Snappy.ReadLength.RISCV64.site start.code 72 4 [⟨.write, tableWord start row, 8⟩]
  let write : Access := ⟨.write, tableWord start row, 8⟩
  refine ⟨event, by simp [event, clearEvents], write, ?_, rfl, lane, fits, rfl⟩
  unfold event Snappy.ReadLength.RISCV64.site
  exact List.mem_append_right _ (List.mem_singleton_self _)

theorem clearStep {start : Call} (entry : Entry image start) (c : Cursor start)
    (row rows : Nat) (pending : row < rows) (fits : rows ≤ 4096)
    (pc : c.cpu.pc = start.code + 72#64)
    (pointer : c.cpu.reg 5 = tableWord start row)
    (limit : c.cpu.reg 7 = tableWord start rows) :
    ∃ after : Cursor start, Path image start.code (clearEvents start row) c.machine after.machine ∧
      after.cpu.pc = start.code + (if row + 1 < rows then 72#64 else 82#64) ∧
      after.cpu.reg 5 = tableWord start (row + 1) ∧
      (∀ r, r ≠ 5 → after.cpu.reg r = c.cpu.reg r) ∧
      after.memory = c.memory.write64 (tableWord start row) 0#64 := by
  have address : c.cpu.reg 5 + (0 : BitVec 12).signExtend 64 = tableWord start row := by
    rw [pointer, show (0 : BitVec 12).signExtend 64 = 0#64 by decide, BitVec.add_zero]
  have region : start.scratchRegion.valid := entry.regions _ (by simp)
  have owned : Writable start (c.cpu.reg 5 + (0 : BitVec 12).signExtend 64) 8 := by
    rw [address]
    exact .inr (.inl (containsOffset region (by change 8 * row + 8 ≤ 32768; omega) (by decide)))
  have align : (c.cpu.reg 5 + (0 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [address, tableWord, scratchOffsetNat entry (by omega)]
    have aligned := entry.scratchAlign
    omega
  obtain ⟨a, p0, aCPU, aMem⟩ := c.store64 entry (site := clearStore) rfl pc 5 0 0 ⟨rfl, rfl⟩ owned align
  have aPC : a.cpu.pc = start.code + 76#64 := by
    simp only [aCPU, CPU.advance, pc, BitVec.add_assoc]
    rfl
  obtain ⟨b, p1, bCPU, bMem⟩ := a.regStep entry (site := clearAdvance) rfl aPC
    (retire_C_ADDI_exact _ _ a.registers 5 8)
  have bPC : b.cpu.pc = start.code + 78#64 := by
    simp only [bCPU, CPU.advance, pc_put, aPC, BitVec.add_assoc]
    rfl
  have bPointer : b.cpu.reg 5 = tableWord start (row + 1) := by
    simp [bCPU, aCPU, reg_put]
    change c.cpu.reg 5 + 8#64 = _
    rw [pointer, tableWord_next]
  have keeps (r : Reg) (other : r ≠ 5) : b.cpu.reg r = c.cpu.reg r := by
    by_cases zero : r = (0 : Reg)
    · subst r; rw [reg_zero, reg_zero]
    · simp only [bCPU, aCPU, reg_advance, reg_put, ite_eq_right zero, ite_eq_right other]
  have bLimit : b.cpu.reg 7 = tableWord start rows := (keeps 7 (by decide)).trans limit
  have target : b.cpu.pc + (-6 : BitVec 13).signExtend 64 = start.code + 72#64 := by
    rw [bPC]
    change start.code + 78#64 + (-6#64) = _
    bv_omega
  have even : start.code.toNat % 2 = 0 := by have h := entry.codeAlign; omega
  have branchAlign : Sail.BitVec.access (b.cpu.pc + (-6 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [target]
    apply pcEven_offset even
    decide
  obtain ⟨after, p2, cpu, mem⟩ := b.branch entry (site := clearControl) rfl bPC 5 7 (-6) .BLTU
    ⟨rfl, rfl⟩ branchAlign
  have jump : branchTaken .BLTU (b.cpu.reg 5) (b.cpu.reg 7) = decide (row + 1 < rows) := by
    rw [branchTaken, bPointer, bLimit]
    unfold tableWord
    rw [scratchOffsetNat entry (by omega), scratchOffsetNat entry (by omega)]
    congr 1
    apply propext
    omega
  have bytes : observed c.cpu clearStore =
      Snappy.ReadLength.RISCV64.site start.code 72 4 [⟨.write, tableWord start row, 8⟩] := by
    change Snappy.ReadLength.RISCV64.instructionFetch c.cpu.pc 4 ++
      [⟨.write, c.cpu.reg 5 + (0 : BitVec 12).signExtend 64, 8⟩] = _
    rw [pc, address]
    rfl
  have next : observed a.cpu clearAdvance = Snappy.ReadLength.RISCV64.site start.code 76 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [aPC]
    rfl
  have again : observed b.cpu clearControl = Snappy.ReadLength.RISCV64.site start.code 78 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [bPC]
    rfl
  refine ⟨after, .next (bytes ▸ p0) (.next (next ▸ p1) (.next (again ▸ p2) (.done _))), ?_, ?_, ?_, ?_⟩
  · rw [cpu, jump, target]
    have exit : (b.cpu.advance 4).pc = start.code + 82#64 := by
      simp only [CPU.advance, bPC, BitVec.add_assoc]
      rfl
    rw [exit]
    by_cases again : row + 1 < rows <;> simp [again]
  · rw [cpu]
    exact bPointer
  · intro r other
    rw [cpu]
    exact keeps r other
  · rw [mem, bMem, aMem, address, reg_zero]
    rfl

end Snappy.CompressBlock.RISCV64
