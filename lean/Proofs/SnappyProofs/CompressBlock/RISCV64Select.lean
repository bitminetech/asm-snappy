import SnappyProofs.CompressBlock.RISCV64TableSize

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)

set_option maxRecDepth 65536

structure SelectedTable (length level : Nat) : Prop where
  within : level ≤ 6
  enough : length ≤ tableCapacity level ∨ level = 6
  earlier : ∀ smaller < level, tableCapacity smaller < length

def selectionTrace (code : Addr) (length first chosen : Nat) : List Event :=
  (List.range' first (chosen - first)).flatMap (sizeRoundTrace code length) ++ sizeRoundTrace code length chosen

def initializeSizeTrace (code : Addr) (length chosen : Nat) : List Event :=
  Snappy.ReadLength.RISCV64.site code 44 2 :: Snappy.ReadLength.RISCV64.site code 46 4 ::
    selectionTrace code length 0 chosen

theorem SelectedTable.unique {length l r : Nat} (a : SelectedTable length l) (b : SelectedTable length r) :
    l = r := by
  by_cases ordered : l < r
  · have tooSmall := b.earlier l ordered
    rcases a.enough with fits | cap
    · omega
    · have limit := b.within
      omega
  · by_cases other : r < l
    · have tooSmall := a.earlier r other
      rcases b.enough with fits | cap
      · omega
      · have limit := a.within
        omega
    · omega

/-- The actual table-size loop terminates after at most one round per
remaining doubling. The selected table is minimal below the cap. -/
theorem chooseTable {start : Call} (entry : Entry image start) (fuel level : Nat) (c : Cursor start)
    (fits : level + fuel = 6) (pc : c.cpu.pc = start.code + 50#64) (values : SizeRegs c.cpu level)
    (length : (c.cpu.reg 18).toNat = start.input.length)
    (earlier : ∀ j < level, tableCapacity j < start.input.length) :
    ∃ after : Cursor start, ∃ trace chosen,
      Path image start.code trace c.machine after.machine ∧ trace.length ≤ 6 * (fuel + 1) ∧
      after.cpu.pc = start.code + 66#64 ∧ SizeRegs after.cpu chosen ∧ SelectedTable start.input.length chosen ∧
      (∀ r, SizeUntouched r → after.cpu.reg r = c.cpu.reg r) ∧ after.memory = c.memory ∧
      (∀ past, OwnsEvents (fun a => Borrowed start a 1) past trace) ∧
      level ≤ chosen ∧ trace = selectionTrace start.code start.input.length level chosen := by
  induction fuel generalizing level c with
  | zero =>
    obtain ⟨after, trace, running, done | next⟩ := sizeRound entry c (by omega) pc values length
    · exact ⟨after, trace, level, running.run, running.bound, done.1, done.2.1,
        ⟨by omega, done.2.2, earlier⟩, running.same, running.memory, running.owns, Nat.le_refl _, by simpa [selectionTrace] using running.exactTrace⟩
    · have room := next.2.2.1
      omega
  | succ fuel ih =>
    obtain ⟨after, trace, running, done | next⟩ := sizeRound entry c (by omega) pc values length
    · refine ⟨after, trace, level, running.run, ?_, done.1, done.2.1,
        ⟨by omega, done.2.2, earlier⟩, running.same, running.memory, running.owns, Nat.le_refl _, by simpa [selectionTrace] using running.exactTrace⟩
      have bound := running.bound
      omega
    · have lengthNext : (after.cpu.reg 18).toNat = start.input.length := by
        rw [running.same 18 (by unfold SizeUntouched; decide), length]
      have earlierNext (j : Nat) (h : j < level + 1) : tableCapacity j < start.input.length := by
        by_cases prev : j < level
        · exact earlier j prev
        · have here : j = level := by omega
          rw [here]
          exact next.2.2.2
      obtain ⟨final, rest, chosen, ran, budget, atEnd, result, selected, keeps, memory, tailOwn, nearer, tailShape⟩ :=
        ih (level + 1) after (by omega) next.1 next.2.1 lengthNext earlierNext
      refine ⟨final, trace ++ rest, chosen, Path.append running.run ran, ?_, atEnd, result, selected,
        fun r other => (keeps r other).trans (running.same r other), memory.trans running.memory,
        fun past => (running.owns past).append (tailOwn (past ++ trace)), by omega, ?_⟩
      · rw [List.length_append]
        have bound := running.bound
        omega
      · have counts : chosen - level = chosen - (level + 1) + 1 := by omega
        rw [running.exactTrace, tailShape]
        unfold selectionTrace
        rw [counts, List.range'_succ, List.flatMap_cons, List.append_assoc]

private def initializeShift : Site := ⟨44, .compressed 0x4b61, .C_LI (24, .Regidx 22)⟩
private def initializeEntries : Site := ⟨46, .base 0x10000393, .ITYPE (256, .Regidx 0, .Regidx 7, .ADDI)⟩

structure TableSizeResult (start : Call) (before after : Cursor start) (trace : List Event) (level : Nat) : Prop where
  ran : Path image start.code trace before.machine after.machine
  cost : trace.length ≤ 44
  pc : after.cpu.pc = start.code + 66#64
  registers : SizeRegs after.cpu level
  selected : SelectedTable start.input.length level
  unchanged : ∀ r, SizeUntouched r → after.cpu.reg r = before.cpu.reg r
  memory : after.memory = before.memory
  owns : ∀ past, OwnsEvents (fun a => Borrowed start a 1) past trace
  exactTrace : trace = initializeSizeTrace start.code start.input.length level

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl

theorem initializeTableSize {start : Call} (entry : Entry image start) (c : Cursor start)
    (pc : c.cpu.pc = start.code + 44#64) (length : (c.cpu.reg 18).toNat = start.input.length) :
    ∃ after : Cursor start, ∃ trace level, TableSizeResult start c after trace level := by
  obtain ⟨a, p0, aCPU, aMem⟩ := c.regStep entry (site := initializeShift) rfl pc (retire_C_LI _ _ c.registers 22 24)
  have aPC : a.cpu.pc = start.code + 46#64 := by simp only [aCPU, CPU.advance, pc_put, pc, BitVec.add_assoc]; rfl
  have configure : RegisterRetires a.machine 4 initializeEntries.instruction ((a.cpu.put 7 256#64).advance 4) := by
    apply retire_register_write _ _ a.registers
    have executed := run_ITYPE (setNextPC a.machine (a.cpu.advance 4).pc)
      a.cpu (a.registers.next (a.cpu.advance 4).pc) 7 0 256 .ADDI
    dsimp only at executed
    rw [reg_zero, show (0 : Addr) + (256 : BitVec 12).signExtend 64 = 256#64 by decide +kernel] at executed
    exact executed
  obtain ⟨b, p1, bCPU, bMem⟩ := a.regStep entry (site := initializeEntries) rfl aPC configure
  have bPC : b.cpu.pc = start.code + 50#64 := by simp only [bCPU, CPU.advance, pc_put, aPC, BitVec.add_assoc]; rfl
  have bLength : (b.cpu.reg 18).toNat = start.input.length := by simpa [bCPU, aCPU, reg_put] using length
  have stage : SizeRegs b.cpu 0 := by
    constructor <;> simp [bCPU, aCPU, reg_put, tableCapacity, tableShift]
  obtain ⟨after, tail, level, ran, time, finished, values, chosen, keeps, memory, tailOwn, _, shape⟩ :=
    chooseTable entry 6 0 b (by decide) bPC stage bLength (fun _ invalid => (Nat.not_lt_zero _ invalid).elim)
  have e0 : observed c.cpu initializeShift = Snappy.ReadLength.RISCV64.site start.code 44 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc]; rfl
  have e1 : observed a.cpu initializeEntries = Snappy.ReadLength.RISCV64.site start.code 46 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [aPC]; rfl
  have head : Path image start.code [Snappy.ReadLength.RISCV64.site start.code 44 2,
      Snappy.ReadLength.RISCV64.site start.code 46 4] c.machine b.machine :=
    .next (e0 ▸ p0) (.next (e1 ▸ p1) (.done _))
  refine ⟨after, _, level, ⟨Path.append head ran, ?_, finished, values, chosen, ?_,
    memory.trans (bMem.trans aMem), ?_, ?_⟩⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · intro r keep
    rw [keeps r keep]
    obtain ⟨_, at7, at22⟩ := keep
    by_cases zero : r = (0 : Reg)
    · subst r; rw [reg_zero, reg_zero]
    · simp only [bCPU, aCPU, reg_advance, reg_put, ite_eq_right zero, ite_eq_right at7, ite_eq_right at22]

  · intro past
    exact (ownsInstructions start.code [(44, 2), (46, 4)] _ past).append (tailOwn _)

  · rw [shape]
    rfl

end Snappy.CompressBlock.RISCV64
