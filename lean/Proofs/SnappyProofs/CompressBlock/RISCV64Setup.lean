import SnappyProofs.CompressBlock.RISCV64Prologue
import SnappyProofs.CompressBlock.RISCV64Control
import SnappyProofs.CompressBlock.RISCV64Restore

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event containsOffset pcEven_offset separatedPoint)
open Snappy.GetUncompressedLength.RISCV64 (retireMove containedAt byteOffsetNat)
open SnappyProofs.ARM64Memory

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

@[simp] private theorem reg_advance (s : CPU) (width : Nat) (r : Reg) :
    (s.advance width).reg r = s.reg r := rfl

private theorem frameCell_kept (start : Call) (count : Nat) (addr : Addr)
    (outside : ∀ i < count, ∀ j < 8, addr ≠ frameAddress start i + BitVec.ofNat 64 j) :
    (frameMemory start count).cells addr = start.memory.cells addr := by
  induction count with
  | zero => rfl
  | succ n ih =>
    unfold frameMemory
    rw [List.range_succ, List.foldl_append]
    change ((frameMemory start n).write64 (frameAddress start n) (start.view.reg savedRegisters[n]!)).cells addr = _
    rw [write64_cells_outside _ _ _ _ (outside n (by omega))]
    exact ih (fun i hi => outside i (by omega))

private theorem savedValue {start : Call} (count i : Nat) (recorded : i < count) (bound : count ≤ 11) :
    (frameMemory start count).read64 (frameAddress start i) = start.view.reg savedRegisters[i]! := by
  induction count with
  | zero => omega
  | succ n ih =>
    unfold frameMemory
    rw [List.range_succ, List.foldl_append]
    change ((frameMemory start n).write64 (frameAddress start n) (start.view.reg savedRegisters[n]!)).read64
      (frameAddress start i) = _
    by_cases current : i = n
    · subst i
      exact write64_read64_same _ _ _
    · have prior : i < n := by omega
      have unchanged : ((frameMemory start n).write64 (frameAddress start n) (start.view.reg savedRegisters[n]!)).read64
          (frameAddress start i) = (frameMemory start n).read64 (frameAddress start i) := by
        apply read64_eq_of_cells
        intro j hj
        apply write64_cells_outside
        intro k hk same
        simp only [frameAddress, BitVec.add_assoc, ← BitVec.ofNat_add] at same
        have offsets := congrArg BitVec.toNat ((BitVec.add_right_inj start.stackRegion.base).mp same)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * i + j < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 8 * n + k < 2 ^ 64)] at offsets
        omega
      rw [unchanged]
      exact ih prior (by omega)

theorem frameSaved_init (start : Call) : FrameSaved start (frameMemory start 11) :=
  fun i hi => savedValue 11 i hi (by decide)

private theorem frameCursor_kept {start : Call} (entry : Entry image start) :
    (frameMemory start 11).read64 start.cursor = start.memory.read64 start.cursor := by
  apply read64_eq_of_cells
  intro i hi
  apply frameCell_kept
  intro slot present j hj equal
  have cv : start.cursorRegion.valid := entry.regions _ (by simp)
  have fv : start.stackRegion.valid := entry.regions _ (by simp)
  have cursorCell : start.cursorRegion.contains (start.cursor + BitVec.ofNat 64 i) 1 :=
    containsOffset cv (by change i + 1 ≤ 8; omega) (by decide)
  have frameCell : start.stackRegion.contains (frameAddress start slot + BitVec.ofNat 64 j) 1 := by
    rw [frameAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact containsOffset fv (by change 8 * slot + j + 1 ≤ 96; omega) (by decide)
  exact separatedPoint (entry.stackSeparate _ (by simp)) frameCell (equal ▸ cursorCell)

private theorem Cursor.readonlyWord {start : Call} (c : Cursor start) (entry : Entry image start)
    {address : Addr} (owned : start.spanRegion.contains address 8) :
    c.memory.read64 address = start.memory.read64 address := by
  apply read64_eq_of_cells
  intro i inside
  have lane := (containedAt (entry.regions start.spanRegion (by simp)) owned inside).2
  exact c.readonlyCell entry (by simp) lane

private def loadCount : Site := ⟨26, .base 0x00853903, .LOAD (8, .Regidx 10, .Regidx 18, false, 8)⟩
private def moveTable : Site := ⟨30, .compressed 0x89ae, .C_MV (.Regidx 19, .Regidx 11)⟩
private def moveCursor : Site := ⟨32, .compressed 0x8a32, .C_MV (.Regidx 20, .Regidx 12)⟩
private def loadOutput : Site := ⟨34, .base 0x00063a83, .LOAD (0, .Regidx 12, .Regidx 21, false, 8)⟩
private def minMatch : Site := ⟨38, .compressed 0x42c5, .C_LI (17, .Regidx 5)⟩
private def chooseBlock : Site := ⟨40, .base 0x36596763, .BTYPE (878, .Regidx 5, .Regidx 18, .BLTU)⟩

structure InputState (start : Call) (c : Cursor start) : Prop where
  atDispatch : c.cpu.pc = start.code + 40#64
  source : c.cpu.reg 9 = start.source
  count : (c.cpu.reg 18).toNat = start.input.length
  table : c.cpu.reg 19 = start.scratch
  cursor : c.cpu.reg 20 = start.cursor
  output : c.cpu.reg 21 = start.target
  threshold : c.cpu.reg 5 = 17#64
  stack : c.cpu.reg 2 = start.stackRegion.base
  link : c.cpu.reg 1 = start.view.reg 1
  fixed : ∀ r : Reg, r = 3 ∨ r = 4 ∨ r = 8 → c.cpu.reg r = start.view.reg r
  frame : FrameSaved start c.memory

def inputTrace (start : Call) : List Event :=
  [Snappy.ReadLength.RISCV64.site start.code 24 2 [⟨.read, start.descriptor, 8⟩],
   Snappy.ReadLength.RISCV64.site start.code 26 4 [⟨.read, start.descriptor + 8#64, 8⟩],
   Snappy.ReadLength.RISCV64.site start.code 30 2,
   Snappy.ReadLength.RISCV64.site start.code 32 2,
   Snappy.ReadLength.RISCV64.site start.code 34 4 [⟨.read, start.cursor, 8⟩],
   Snappy.ReadLength.RISCV64.site start.code 38 2]

/-- The descriptor and initial write cursor are read from the checked caller
memory after the actual prologue has saved each callee register. -/
theorem loadInputsExact {start : Call} (entry : Entry image start) (initial : Cursor start)
    (cpu : initial.cpu = frameCPU start 11) (memory : initial.memory = frameMemory start 11) :
    ∃ after : Cursor start, Path image start.code (inputTrace start) initial.machine after.machine ∧
      InputState start after ∧ after.memory = initial.memory := by
  have atStart : initial.cpu.pc = start.code + 24#64 := by
    rw [cpu]
    exact congrArg (fun pc => pc + 24#64) entry.pc
  obtain ⟨descriptor, table, cursor⟩ := entry.arguments
  have arg0 : initial.cpu.reg 10 = start.descriptor := by
    rw [cpu]
    exact descriptor
  have region : start.spanRegion.valid := entry.regions _ (by simp)
  have lo : start.spanRegion.contains start.descriptor 8 := by
    have first := containsOffset (offset := 0) (width := 8) region (by change 0 + 8 ≤ 16; decide) (by decide)
    change start.spanRegion.contains start.spanRegion.base 8
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using first
  have hi : start.spanRegion.contains (start.descriptor + 8#64) 8 :=
    containsOffset (offset := 8) (width := 8) region (by change 8 + 8 ≤ 16; decide) (by decide)
  have firstOwns : Readable start (initial.cpu.reg 10) 8 := by
    rw [arg0]
    exact .inl (.inl lo)
  have firstAlign : (initial.cpu.reg 10).toNat % 8 = 0 := by rw [arg0]; exact entry.spanAlign
  obtain ⟨a, p0, aCPU, aMem⟩ := initial.loadSpanPointer entry atStart firstOwns firstAlign
  have aPC : a.cpu.pc = start.code + 26#64 := by
    simp only [aCPU, CPU.advance, pc_put, atStart, BitVec.add_assoc]
    rfl
  have aArg : a.cpu.reg 10 = start.descriptor := by rw [aCPU]; simpa [reg_put] using arg0
  have secondAddr : a.cpu.reg 10 + (8 : BitVec 12).signExtend 64 = start.descriptor + 8#64 := by
    rw [aArg]
    rfl
  have secondOwns : Readable start (a.cpu.reg 10 + (8 : BitVec 12).signExtend 64) 8 := by
    rw [secondAddr]; exact .inl (.inl hi)
  have secondAlign : (a.cpu.reg 10 + (8 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [secondAddr]
    change (start.spanRegion.base + BitVec.ofNat 64 8).toNat % 8 = 0
    rw [byteOffsetNat region (by change 8 < 16; decide)]
    have align := entry.spanAlign
    change (start.descriptor.toNat + 8) % 8 = 0
    omega
  obtain ⟨b, p1, bCPU, bMem⟩ := a.load64 entry (site := loadCount) rfl aPC 10 18 8 ⟨rfl, rfl⟩ secondOwns secondAlign
  have bPC : b.cpu.pc = start.code + 30#64 := by simp only [bCPU, CPU.advance, pc_put, aPC, BitVec.add_assoc]; rfl
  obtain ⟨c, p2, cCPU, cMem⟩ := b.regStep entry (site := moveTable) rfl bPC (retireMove _ _ b.registers 19 11)
  have cPC : c.cpu.pc = start.code + 32#64 := by simp only [cCPU, CPU.advance, pc_put, bPC, BitVec.add_assoc]; rfl
  obtain ⟨d, p3, dCPU, dMem⟩ := c.regStep entry (site := moveCursor) rfl cPC (retireMove _ _ c.registers 20 12)
  have dPC : d.cpu.pc = start.code + 34#64 := by simp only [dCPU, CPU.advance, pc_put, cPC, BitVec.add_assoc]; rfl
  have dArg : d.cpu.reg 12 = start.cursor := by
    simpa [dCPU, cCPU, bCPU, aCPU, cpu, frameCPU, reg_put] using cursor
  have thirdAddr : d.cpu.reg 12 + (0 : BitVec 12).signExtend 64 = start.cursor := by
    rw [dArg, show (0 : BitVec 12).signExtend 64 = 0#64 by decide, BitVec.add_zero]
  have thirdOwns : Readable start (d.cpu.reg 12 + (0 : BitVec 12).signExtend 64) 8 := by
    rw [thirdAddr]
    have owned := containsOffset (offset := 0) (width := 8) (entry.regions start.cursorRegion (by simp))
      (by change 0 + 8 ≤ 8; decide) (by decide)
    apply Or.inl
    apply Or.inr
    apply Or.inr
    change start.cursorRegion.contains start.cursorRegion.base 8
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using owned
  have thirdAlign : (d.cpu.reg 12 + (0 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [thirdAddr]; exact entry.cursorAlign
  obtain ⟨e, p4, eCPU, eMem⟩ := d.load64 entry (site := loadOutput) rfl dPC 12 21 0 ⟨rfl, rfl⟩ thirdOwns thirdAlign
  have ePC : e.cpu.pc = start.code + 38#64 := by simp only [eCPU, CPU.advance, pc_put, dPC, BitVec.add_assoc]; rfl
  obtain ⟨f, p5, fCPU, fMem⟩ := e.regStep entry (site := minMatch) rfl ePC (retire_C_LI _ _ e.registers 5 17)
  have fPC : f.cpu.pc = start.code + 40#64 := by simp only [fCPU, CPU.advance, pc_put, ePC, BitVec.add_assoc]; rfl
  have retained : f.memory = initial.memory := fMem.trans (eMem.trans (dMem.trans (cMem.trans (bMem.trans aMem))))
  have source : initial.memory.read64 (initial.cpu.reg 10) = start.source := by
    rw [arg0]
    exact (initial.readonlyWord entry lo).trans entry.span.1
  have length : (a.memory.read64 (a.cpu.reg 10 + (8 : BitVec 12).signExtend 64)).toNat = start.input.length := by
    rw [secondAddr]
    exact (congrArg BitVec.toNat (a.readonlyWord entry hi)).trans entry.span.2
  have output : d.memory.read64 (d.cpu.reg 12 + (0 : BitVec 12).signExtend 64) = start.target := by
    rw [thirdAddr, dMem, cMem, bMem, aMem, memory]
    exact (frameCursor_kept entry).trans entry.output
  have o0 : observed initial.cpu (⟨24, .compressed 0x6104, .C_LD (0, .Cregidx 2, .Cregidx 1)⟩ : Site) =
      Snappy.ReadLength.RISCV64.site start.code 24 2 [⟨.read, start.descriptor, 8⟩] := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [atStart]
    change Snappy.ReadLength.RISCV64.instructionFetch _ 2 ++
      [⟨.read, initial.cpu.reg 10 + 0#64, 8⟩] = _
    rw [arg0, BitVec.add_zero]
  have o1 : observed a.cpu loadCount = Snappy.ReadLength.RISCV64.site start.code 26 4
      [⟨.read, start.descriptor + 8#64, 8⟩] := by
    change Snappy.ReadLength.RISCV64.instructionFetch a.cpu.pc 4 ++
      [⟨.read, a.cpu.reg 10 + (8 : BitVec 12).signExtend 64, 8⟩] = _
    rw [aPC, secondAddr]
    rfl
  have o2 : observed b.cpu moveTable = Snappy.ReadLength.RISCV64.site start.code 30 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [bPC]; rfl
  have o3 : observed c.cpu moveCursor = Snappy.ReadLength.RISCV64.site start.code 32 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [cPC]; rfl
  have o4 : observed d.cpu loadOutput = Snappy.ReadLength.RISCV64.site start.code 34 4
      [⟨.read, start.cursor, 8⟩] := by
    change Snappy.ReadLength.RISCV64.instructionFetch d.cpu.pc 4 ++
      [⟨.read, d.cpu.reg 12 + (0 : BitVec 12).signExtend 64, 8⟩] = _
    rw [dPC, thirdAddr]
    rfl
  have o5 : observed e.cpu minMatch = Snappy.ReadLength.RISCV64.site start.code 38 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [ePC]; rfl
  refine ⟨f, .next (o0 ▸ p0) (.next (o1 ▸ p1) (.next (o2 ▸ p2) (.next (o3 ▸ p3)
      (.next (o4 ▸ p4) (.next (o5 ▸ p5) (.done _)))))),
    ⟨fPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, retained⟩
  · simpa [fCPU, eCPU, dCPU, cCPU, bCPU, aCPU, reg_put] using source
  · simpa [fCPU, eCPU, dCPU, cCPU, bCPU, reg_put] using length
  · simpa [fCPU, eCPU, dCPU, cCPU, bCPU, aCPU, cpu, frameCPU, reg_put] using table
  · simpa [fCPU, eCPU, dCPU, cCPU, bCPU, aCPU, cpu, frameCPU, reg_put] using cursor
  · simpa [fCPU, eCPU, reg_put] using output
  · simp [fCPU, reg_put] <;> rfl
  · simp [fCPU, eCPU, dCPU, cCPU, bCPU, aCPU, cpu, frameCPU, reg_put]
  · simp [fCPU, eCPU, dCPU, cCPU, bCPU, aCPU, cpu, frameCPU, reg_put]
  · intro r preserved
    rcases preserved with rfl | rfl | rfl <;>
      simp [fCPU, eCPU, dCPU, cCPU, bCPU, aCPU, cpu, frameCPU, reg_put]
  · rw [retained, memory]
    exact frameSaved_init start

theorem loadInputs {start : Call} (entry : Entry image start) (initial : Cursor start)
    (cpu : initial.cpu = frameCPU start 11) (memory : initial.memory = frameMemory start 11) :
    ∃ after : Cursor start, ∃ trace, Path image start.code trace initial.machine after.machine ∧
      trace.length = 6 ∧ InputState start after ∧ after.memory = initial.memory := by
  obtain ⟨after, ran, ready, unchanged⟩ := loadInputsExact entry initial cpu memory
  exact ⟨after, _, ran, rfl, ready, unchanged⟩

theorem dispatchEvent {start : Call} {c : Cursor start} (ready : InputState start c) :
    observed c.cpu chooseBlock = Snappy.ReadLength.RISCV64.site start.code 40 4 := by
  unfold observed Snappy.ReadLength.RISCV64.site
  rw [ready.atDispatch]
  rfl

theorem dispatch {start : Call} (entry : Entry image start) (c : Cursor start) (ready : InputState start c) :
    ∃ after : Cursor start, Retirement image start.code (observed c.cpu chooseBlock) c.machine after.machine ∧
      after.cpu = {c.cpu with pc := start.code + if start.input.length < 17 then 918#64 else 44#64} ∧
      after.memory = c.memory := by
  have even : start.code.toNat % 2 = 0 := by have h := entry.codeAlign; omega
  have inside : Sail.BitVec.access (c.cpu.pc + (878 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [ready.atDispatch, BitVec.add_assoc]
    apply pcEven_offset even
    decide
  obtain ⟨after, ran, cpu, memory⟩ := c.branch entry (site := chooseBlock) rfl ready.atDispatch
    18 5 878 .BLTU ⟨rfl, rfl⟩ inside
  refine ⟨after, ran, ?_, memory⟩
  rw [cpu]
  simp only [branchTaken, ready.count, ready.threshold, ready.atDispatch, CPU.advance, BitVec.add_assoc]
  by_cases short : start.input.length < 17 <;> simp [short] <;> rfl

end Snappy.CompressBlock.RISCV64
