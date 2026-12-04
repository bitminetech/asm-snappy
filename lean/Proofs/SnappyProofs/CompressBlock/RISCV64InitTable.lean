import SnappyProofs.CompressBlock.RISCV64Trace
import SnappyProofs.CompressBlock.RISCV64Select
import SnappyProofs.CompressBlock.RISCV64ClearLoop

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.GetUncompressedLength.RISCV64 (retireAdd retireMove)
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.UncompressBlock.RISCV64 (Covers OwnsEvents)

set_option maxRecDepth 65536

private def bytesInTable : Site := ⟨66, .compressed 0x0386, .C_SLLI (1, .Regidx 7)⟩
private def tableLimit : Site := ⟨68, .compressed 0x93ce, .C_ADD (.Regidx 7, .Regidx 19)⟩
private def clearStart : Site := ⟨70, .compressed 0x82ce, .C_MV (.Regidx 5, .Regidx 19)⟩

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl

def tableRows (level : Nat) : Nat := tableCapacity level / 4

theorem tableRows_size {level : Nat} (valid : level ≤ 6) :
    8 * tableRows level = 2 * tableCapacity level := by
  have choices : level = 0 ∨ level = 1 ∨ level = 2 ∨ level = 3 ∨ level = 4 ∨ level = 5 ∨ level = 6 := by
    omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem tableRows_bounds {level : Nat} (valid : level ≤ 6) : 0 < tableRows level ∧ tableRows level ≤ 4096 := by
  have size := tableRows_size valid
  have limits := tableCapacity_bounds valid
  omega

private theorem doubledCapacity {level : Nat} (valid : level ≤ 6) :
    BitVec.ofNat 64 (tableCapacity level) <<< 1 = BitVec.ofNat 64 (8 * tableRows level) := by
  rw [tableRows_size valid]
  apply BitVec.eq_of_toNat_eq
  have fit := (tableCapacity_bounds valid).2
  have bounded : tableCapacity level < 2 ^ 64 := by omega
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt bounded, Nat.mul_comm]

def clearUntouched (r : Reg) : Prop := r ≠ 5 ∧ r ≠ 7

private def clearPrelude (code : Addr) : List Event :=
  [Snappy.ReadLength.RISCV64.site code 66 2, Snappy.ReadLength.RISCV64.site code 68 2,
   Snappy.ReadLength.RISCV64.site code 70 2]

def initializeClearTrace (start : Call) (level : Nat) : List Event :=
  clearPrelude start.code ++ clearTrace start 0 (tableRows level)

structure ZeroTable (start : Call) (before after : Cursor start) (level : Nat) (trace : List Event) : Prop where
  ran : Path image start.code trace before.machine after.machine
  cost : trace.length ≤ 3 + 3 * tableRows level
  pc : after.cpu.pc = start.code + 82#64
  unchanged : ∀ r, clearUntouched r → after.cpu.reg r = before.cpu.reg r
  memory : after.memory = clearedMemory start before.memory 0 (tableRows level)
  covered : ∀ i < 2 * tableCapacity level, Covers trace (start.scratch + BitVec.ofNat 64 i)
  exactTrace : trace = initializeClearTrace start level
  owns : ∀ past, OwnsEvents (fun a => Borrowed start a 1) past trace

/-- The table's absolute end is representable thanks to the admitted scratch
mapping. All selected slots are written by the linked clearing loop. -/
theorem initializeZeroTable {start : Call} (entry : Entry image start) (a : Cursor start) (level : Nat)
    (valid : level ≤ 6) (pc : a.cpu.pc = start.code + 66#64)
    (regs : SizeRegs a.cpu level) (table : a.cpu.reg 19 = start.scratch) :
    ∃ after : Cursor start, ∃ trace, ZeroTable start a after level trace := by
  obtain ⟨b, p0, bCPU, bMem⟩ := a.regStep entry (site := bytesInTable) rfl pc
    (retire_C_SLLI_exact _ _ a.registers 7 1)
  have bPC : b.cpu.pc = start.code + 68#64 := by simp only [bCPU, CPU.advance, pc_put, pc, BitVec.add_assoc]; rfl
  obtain ⟨c, p1, cCPU, cMem⟩ := b.regStep entry (site := tableLimit) rfl bPC
    (retireAdd _ _ b.registers 7 19)
  have cPC : c.cpu.pc = start.code + 70#64 := by simp only [cCPU, CPU.advance, pc_put, bPC, BitVec.add_assoc]; rfl
  obtain ⟨d, p2, dCPU, dMem⟩ := c.regStep entry (site := clearStart) rfl cPC
    (retireMove _ _ c.registers 5 19)
  have dPC : d.cpu.pc = start.code + 72#64 := by simp only [dCPU, CPU.advance, pc_put, cPC, BitVec.add_assoc]; rfl
  have pointer : d.cpu.reg 5 = tableWord start 0 := by
    have t : a.cpu.reg 19#5 = start.scratch := table
    simp [dCPU, cCPU, bCPU, reg_put, tableWord, t]
  have width : d.cpu.reg 7 = tableWord start (tableRows level) := by
    have t : a.cpu.reg 19#5 = start.scratch := table
    have available : a.cpu.reg 7#5 = BitVec.ofNat 64 (tableCapacity level) := regs.entries
    simp [dCPU, cCPU, bCPU, reg_put, t, available, doubledCapacity valid, tableWord, BitVec.add_comm]
  have ⟨positive, fits⟩ := tableRows_bounds valid
  let count := tableRows level - 1
  have rows : count + 1 = tableRows level := Nat.sub_add_cancel (by omega)
  obtain ⟨after, ran, finished, _, preserved, memory⟩ := clearRange entry d 0 (tableRows level) count
    (by simpa only [Nat.zero_add] using rows) fits dPC pointer width
  rw [rows] at ran memory
  have t0 : observed a.cpu bytesInTable = Snappy.ReadLength.RISCV64.site start.code 66 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc]; rfl
  have t1 : observed b.cpu tableLimit = Snappy.ReadLength.RISCV64.site start.code 68 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [bPC]; rfl
  have t2 : observed c.cpu clearStart = Snappy.ReadLength.RISCV64.site start.code 70 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [cPC]; rfl
  have chain : Path image start.code (initializeClearTrace start level) a.machine after.machine :=
    .next (t0 ▸ p0) (.next (t1 ▸ p1) (.next (t2 ▸ p2) ran))
  refine ⟨after, _, ⟨chain, ?_, finished, ?_, ?_, ?_, rfl, ?_⟩⟩
  · have cost : ∀ j n, (clearTrace start j n).length = 3 * n := by
      intro j n
      induction n generalizing j with
      | zero => rfl
      | succ n ih =>
        change (clearEvents start j ++ clearTrace start (j + 1) n).length = 3 * (n + 1)
        simp only [List.length_append, ih]
        change 3 + 3 * n = 3 * (n + 1)
        omega
    simp only [initializeClearTrace, clearPrelude, List.cons_append, List.nil_append, List.length_cons, cost]
    omega
  · intro r keeps
    rw [preserved r keeps.1]
    have ⟨p5, p7⟩ := keeps
    by_cases zero : r = (0 : Reg)
    · subst r; rw [reg_zero, reg_zero]
    · simp only [dCPU, cCPU, bCPU, reg_advance, reg_put, ite_eq_right zero, ite_eq_right p5, ite_eq_right p7]
  · rw [memory, dMem, cMem, bMem]
  · intro i inside
    have covered := clearCoverage start (tableRows level) i (by rw [tableRows_size valid]; exact inside)
    exact Covers.prepend (earlier := [_ , _, _]) covered

  · intro past
    exact (ownsInstructions start.code [(66, 2), (68, 2), (70, 2)] _ past).append
      (clearOwnership start 0 (tableRows level) _)

theorem clearedOutsideScratch {start : Call} (entry : Entry image start) (memory : Memory)
    (row count : Nat) (fit : row + count ≤ 4096) (a : Addr) (outside : ¬start.scratchRegion.contains a 1) :
    (clearedMemory start memory row count).cells a = memory.cells a := by
  induction count generalizing memory row with
  | zero => rfl
  | succ count ih =>
    unfold clearedMemory
    rw [List.range'_succ, List.foldl_cons]
    change (clearedMemory start (memory.write64 (tableWord start row) 0#64) (row + 1) count).cells a = _
    rw [ih _ _ (by omega)]
    apply SnappyProofs.ARM64Memory.write64_cells_outside
    intro i inside alias
    apply outside
    rw [alias, tableWord, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact Snappy.ReadLength.RISCV64.containsOffset (entry.regions start.scratchRegion (by simp))
      (by change 8 * row + i + 1 ≤ 32768; omega) (by decide)

theorem initializeClearTrace_public {left right : Call} (shared : PublicEq left right) (level : Nat) :
    initializeClearTrace left level = initializeClearTrace right level := by
  have events : clearEvents left = clearEvents right := by
    funext index
    simp only [clearEvents, tableWord, shared.code, shared.scratch]
  simp only [initializeClearTrace, clearTrace, events, shared.code]

end Snappy.CompressBlock.RISCV64
