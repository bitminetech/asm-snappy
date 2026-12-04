import SnappyProofs.CompressBlock.RISCV64Trace
import SnappyProofs.CompressBlock.RISCV64Setup
import SnappyProofs.CompressBlock.RISCV64Stores

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.GetUncompressedLength.RISCV64 (containedAt)
open Snappy.ReadLength.RISCV64 (Event containsOffset separatedPoint)
open SnappyProofs.ARM64Memory

set_option maxRecDepth 65536

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) :
    (s.advance n).reg r = s.reg r := rfl

private def storeCursorSite : Site := ⟨1024, .base 0x015a3023, .STORE (0, .Regidx 21, .Regidx 20, 8)⟩
private def successSite : Site := ⟨1028, .compressed 0x4501, .C_LI (0, .Regidx 10)⟩

private theorem cursorOwns {start : Call} (entry : Entry image start) :
    start.cursorRegion.contains start.cursor 8 := by
  have inside := containsOffset (offset := 0) (width := 8) (entry.regions start.cursorRegion (by simp))
    (by change 0 + 8 ≤ 8; decide) (by decide)
  change start.cursorRegion.contains start.cursorRegion.base 8
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using inside

private theorem cursor_keeps_frame {start : Call} (entry : Entry image start) {memory : Memory}
    (saved : FrameSaved start memory) (value : Addr) :
    FrameSaved start (memory.write64 start.cursor value) := by
  intro slot below
  rw [← saved slot below]
  apply read64_eq_of_cells
  intro i small
  apply write64_cells_outside
  intro j hj same
  have cursorCell := (containedAt (entry.regions start.cursorRegion (by simp)) (cursorOwns entry) hj).2
  have stackCell : start.stackRegion.contains (frameAddress start slot + BitVec.ofNat 64 i) 1 := by
    rw [frameAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact containsOffset (entry.regions start.stackRegion (by simp)) (by change 8 * slot + i + 1 ≤ 96; omega) (by decide)
  exact separatedPoint (entry.stackSeparate start.cursorRegion (by simp)) stackCell (same.symm ▸ cursorCell)

private theorem preserved_membership (r : Reg) (abi : Preserved r) :
    r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r ∈ savedRegisters := by
  rcases abi with h | h | h | h | h | nine | intervals
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · subst r
    exact .inr (.inr (.inr (.inr (.inr (by decide)))))
  · have check : ∀ reg : Reg, reg.toNat ≥ 18 ∧ reg.toNat ≤ 27 → reg ∈ savedRegisters := by decide +kernel
    exact .inr (.inr (.inr (.inr (.inr (check r intervals)))))

def publicationTrace (start : Call) : List Event :=
  Snappy.ReadLength.RISCV64.site start.code 1024 4 [⟨.write, start.cursor, 8⟩] ::
    Snappy.ReadLength.RISCV64.site start.code 1028 2 ::
      ((List.range 11).map (restoreEvent start) ++
        [Snappy.ReadLength.RISCV64.site start.code 1052 2, Snappy.ReadLength.RISCV64.site start.code 1054 2])

structure Published (start : Call) (before after : Cursor start) (trace : List Event) : Prop where
  run : Path image start.code trace before.machine after.machine
  steps : trace.length = 15
  returned : after.cpu.pc = start.view.reg 1
  status : after.cpu.reg 10 = 0#64
  preserved : ∀ r, Preserved r → after.cpu.reg r = start.view.reg r
  memory : after.memory = before.memory.write64 start.cursor (before.cpu.reg 21)
  exactTrace : trace = publicationTrace start

theorem publish {start : Call} (entry : Entry image start) (c : Cursor start)
    (pc : c.cpu.pc = start.code + 1024#64) (cursor : c.cpu.reg 20 = start.cursor)
    (stack : c.cpu.reg 2 = start.stackRegion.base) (link : c.cpu.reg 1 = start.view.reg 1)
    (preserved : ∀ r : Reg, r = 3 ∨ r = 4 ∨ r = 8 → c.cpu.reg r = start.view.reg r)
    (saved : FrameSaved start c.memory) : ∃ after : Cursor start, ∃ trace, Published start c after trace := by
  have dest : c.cpu.reg 20 + (0 : BitVec 12).signExtend 64 = start.cursor := by
    rw [cursor, show (0 : BitVec 12).signExtend 64 = 0#64 by decide, BitVec.add_zero]
  have owns : Writable start (c.cpu.reg 20 + (0 : BitVec 12).signExtend 64) 8 := by
    rw [dest]
    exact .inl (cursorOwns entry)
  have aligned : (c.cpu.reg 20 + (0 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [dest]
    exact entry.cursorAlign
  obtain ⟨wrote, p0, wCPU, wMem⟩ := c.store64 entry (site := storeCursorSite) rfl pc 20 21 0
    ⟨rfl, rfl⟩ owns aligned
  have wPC : wrote.cpu.pc = start.code + 1028#64 := by
    simp only [wCPU, CPU.advance, pc, BitVec.add_assoc]
    rfl
  obtain ⟨ready, p1, rCPU, rMem⟩ := wrote.regStep entry (site := successSite) rfl wPC
    (retire_C_LI _ _ wrote.registers 10 0)
  have readyPC : ready.cpu.pc = start.code + 1030#64 := by
    simp only [rCPU, CPU.advance, pc_put, wPC, BitVec.add_assoc]
    rfl
  have readySP : ready.cpu.reg 2 = start.stackRegion.base := by
    simpa [rCPU, wCPU, reg_put] using stack
  have written : ready.memory = c.memory.write64 start.cursor (c.cpu.reg 21) := by
    rw [rMem, wMem, dest]
  have savedReady : FrameSaved start ready.memory := written.symm ▸ cursor_keeps_frame entry saved (c.cpu.reg 21)
  obtain ⟨restored, restoredPath, restoredPC, restoredRegs, restoredMem⟩ :=
    restoreFrame entry ready readyPC readySP savedReady
  have stackRestored : restored.cpu.reg 2 = start.stackRegion.base := by
    rw [restoredRegs, ite_eq_right (by decide : (2 : Reg) ∉ savedRegisters)]
    exact readySP
  have linkRestored : restored.cpu.reg 1 = start.view.reg 1 := by
    rw [restoredRegs, ite_eq_right (by decide : (1 : Reg) ∉ savedRegisters)]
    simpa [rCPU, wCPU, reg_put] using link
  obtain ⟨after, returned, afterPC, afterRegs, afterMem⟩ := returnToCaller entry restored restoredPC stackRestored linkRestored
  have o0 : observed c.cpu storeCursorSite =
      Snappy.ReadLength.RISCV64.site start.code 1024 4 [⟨.write, start.cursor, 8⟩] := by
    change Snappy.ReadLength.RISCV64.instructionFetch c.cpu.pc 4 ++
      [⟨.write, c.cpu.reg 20 + (0 : BitVec 12).signExtend 64, 8⟩] = _
    rw [pc, dest]
    rfl
  have o1 : observed wrote.cpu successSite = Snappy.ReadLength.RISCV64.site start.code 1028 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [wPC]; rfl
  have path : Path image start.code (publicationTrace start) c.machine after.machine :=
    .next (o0 ▸ p0) (.next (o1 ▸ p1) (Path.append restoredPath returned))
  refine ⟨after, _, .mk path ?_ afterPC ?_ ?_ ?_ rfl⟩
  · simp [publicationTrace]
  · rw [afterRegs, ite_eq_right (by decide : (10 : Reg) ≠ 2#5), restoredRegs,
      ite_eq_right (by decide : (10 : Reg) ∉ savedRegisters)]
    simp [rCPU, reg_put]
  · intro r abi
    rcases preserved_membership r abi with h | h | h | h | h | member
    · subst r
      rw [afterRegs, ite_eq_right (by decide : (1 : Reg) ≠ 2#5)]
      exact linkRestored
    · subst r
      rw [afterRegs, ite_eq_left (show (2 : Reg) = 2#5 from rfl)]
      rfl
    · subst r
      rw [afterRegs, ite_eq_right (by decide : (3 : Reg) ≠ 2#5), restoredRegs,
        ite_eq_right (by decide : (3 : Reg) ∉ savedRegisters)]
      simpa [rCPU, wCPU, reg_put] using preserved 3 (.inl rfl)
    · subst r
      rw [afterRegs, ite_eq_right (by decide : (4 : Reg) ≠ 2#5), restoredRegs,
        ite_eq_right (by decide : (4 : Reg) ∉ savedRegisters)]
      simpa [rCPU, wCPU, reg_put] using preserved 4 (.inr (.inl rfl))
    · subst r
      rw [afterRegs, ite_eq_right (by decide : (8 : Reg) ≠ 2#5), restoredRegs,
        ite_eq_right (by decide : (8 : Reg) ∉ savedRegisters)]
      simpa [rCPU, wCPU, reg_put] using preserved 8 (.inr (.inr rfl))
    · have notSP : r ≠ 2#5 := by intro equal; subst r; exact (by decide : (2 : Reg) ∉ savedRegisters) member
      rw [afterRegs, ite_eq_right notSP, restoredRegs, ite_eq_left member]
  · exact afterMem.trans (restoredMem.trans written)

end Snappy.CompressBlock.RISCV64
