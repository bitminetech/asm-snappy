import SnappyProofs.FrameUncompress.X86_64LocalRows
import SnappyProofs.FrameUncompress.X86_64DataGate

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)

def blockSlackEvents (p : Placement) : List (List Access) :=
  [fetchEvent p.code 352 3, fetchEvent p.code 355 3]

set_option maxRecDepth 25000 in
private theorem slackRows :
    CheckedRow 352 ⟨.mov .q (.reg .rdx) (.reg .r13), 3⟩ ∧
    CheckedRow 355 ⟨.bin .sub .q (.reg .rdx) (.reg .rbp), 3⟩ := by decide +kernel

theorem replayBlockSlackDetailed {start : Invocation} (entry : Entry start) {s : Cpu}
    (pc : s.rip = start.place.code + 352#64) (live : s.ms = none) (cells : CellFrame start s.mem) :
    ∃ final, Path start.place.code (blockSlackEvents start.place) s final ∧
      final.rip = start.place.code + 358#64 ∧ final.ms = none ∧ final.mem = s.mem ∧
      final.regs = s.regs.set .rdx (s.regs.r13 - s.regs.rbp) ∧
      Snappy.UncompressBlock.X86_64.preserved final = Snappy.UncompressBlock.X86_64.preserved s := by
  let a := move s 3 .q .rdx s.regs.r13
  let final := subtractRegs a .rdx .rbp 3
  have aPC : a.rip = start.place.code + 355#64 := by
    change s.rip + 3#64 = _
    rw [pc, BitVec.add_assoc] <;> rfl
  have finalPC : final.rip = start.place.code + 358#64 := by
    change a.rip + 3#64 = _
    rw [aPC, BitVec.add_assoc] <;> rfl
  have p0 := fetchOnlyRow (before := s) (after := a) entry slackRows.1 cells pc live live
    (moveWord s live .rdx .r13 3) rfl
  have p1 := fetchOnlyRow (before := a) (after := final) entry slackRows.2 cells aPC live live
    (subtractRegsStep a live .rdx .rbp 3) rfl
  exact ⟨final, p0.append p1, finalPC, live, rfl, rfl, rfl⟩

theorem replayBlockSlack {start : Invocation} (entry : Entry start) {s : Cpu}
    (pc : s.rip = start.place.code + 352#64) (live : s.ms = none) (cells : CellFrame start s.mem) :
    ∃ final, Path start.place.code (blockSlackEvents start.place) s final ∧
      final.rip = start.place.code + 358#64 ∧ final.ms = none ∧ final.mem = s.mem ∧
      final.regs = s.regs.set .rdx (s.regs.r13 - s.regs.rbp) := by
  obtain ⟨final, ran, next, live, memory, regs, _⟩ := replayBlockSlackDetailed entry pc live cells
  exact ⟨final, ran, next, live, memory, regs⟩

private def consumePointer : Instr := ⟨.bin .add .q (.mem (direct .rsp)) (.reg .rcx), 4⟩
private def consumeLength : Instr := ⟨.bin .sub .q (.mem (direct .rsp 8)) (.reg .rcx), 5⟩

private def advancedPointer (s : Cpu) : Cpu :=
  let value := s.mem.readSize .q s.regs.rsp
  store (s.setFlags (Flags.add .q value s.regs.rcx s.flags)) 4 .q s.regs.rsp (value + s.regs.rcx)

private def reducedLength (s : Cpu) : Cpu :=
  let addr := s.regs.rsp + 8#64
  let value := s.mem.readSize .q addr
  store (s.setFlags (Flags.sub .q value s.regs.rcx s.flags)) 5 .q addr (value - s.regs.rcx)

set_option linter.unusedSimpArgs false in
private theorem advancePointerStep (s : Cpu) (live : s.ms = none) : step consumePointer s = advancedPointer s := by
  simp [consumePointer, advancedPointer, step, Cpu.stopped, live, direct, Ea.offset,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem,
    Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, store, Flags.addResult]

set_option linter.unusedSimpArgs false in
private theorem reduceLengthStep (s : Cpu) (live : s.ms = none) : step consumeLength s = reducedLength s := by
  simp [consumeLength, reducedLength, step, Cpu.stopped, live, direct, Ea.offset,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem,
    Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, store, Flags.subResult]

set_option maxRecDepth 25000 in
private theorem adjustmentRows : CheckedRow 367 consumePointer ∧ CheckedRow 371 consumeLength := by decide +kernel

def blockAdjustEvents (p : Placement) : List (List Access) :=
  [fetchEvent p.code 367 4 ++ [⟨.read, p.frameStart + 8#64, 8⟩, ⟨.write, p.frameStart + 8#64, 8⟩],
    fetchEvent p.code 371 5 ++ [⟨.read, p.frameStart + 16#64, 8⟩, ⟨.write, p.frameStart + 16#64, 8⟩]]

structure BlockAdjustment (start : Invocation) (before final : Cpu) : Prop where
  pc : final.rip = start.place.code + 376#64
  live : final.ms = none
  cells : CellFrame start final.mem
  regs : final.regs = before.regs
  direction : final.flags.df = before.flags.df
  kept : Snappy.UncompressBlock.X86_64.preserved final = Snappy.UncompressBlock.X86_64.preserved before
  memory : final.mem = (before.mem.writeSize .q (start.place.frameStart + 8#64)
    (before.mem.readSize .q (start.place.frameStart + 8#64) + before.regs.rcx)).writeSize .q
      (start.place.frameStart + 16#64)
      (before.mem.readSize .q (start.place.frameStart + 16#64) - before.regs.rcx)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem replayBlockAdjust {start : Invocation} (entry : Entry start) {s : Cpu}
    (pc : s.rip = start.place.code + 367#64) (live : s.ms = none) (cells : CellFrame start s.mem)
    (stack : s.regs.rsp = start.place.frameStart + 8#64) :
    ∃ final, Path start.place.code (blockAdjustEvents start.place) s final ∧ BlockAdjustment start s final := by
  let a := advancedPointer s
  let final := reducedLength a
  have aPC : a.rip = start.place.code + 371#64 := by
    change s.rip + 4#64 = _
    rw [pc, BitVec.add_assoc] <;> rfl
  have finalPC : final.rip = start.place.code + 376#64 := by
    change a.rip + 5#64 = _
    rw [aPC, BitVec.add_assoc] <;> rfl
  have sizeAddress : a.regs.rsp + 8#64 = start.place.frameStart + 16#64 := by
    change s.regs.rsp + 8#64 = _
    rw [stack, BitVec.add_assoc] <;> rfl
  have aMem : a.mem = s.mem.writeSize .q (start.place.frameStart + 8#64)
      (s.mem.readSize .q (start.place.frameStart + 8#64) + s.regs.rcx) := by
    change s.mem.writeSize .q s.regs.rsp (s.mem.readSize .q s.regs.rsp + s.regs.rcx) = _
    rw [stack]
  have sizeUnchanged : a.mem.readSize .q (start.place.frameStart + 16#64) =
      s.mem.readSize .q (start.place.frameStart + 16#64) := by
    rw [aMem, Snappy.GetUncompressedLength.X86_64.readOtherWord _
      (localWordsApart entry (l := 16) (r := 8) (by decide) (by decide) (by decide))]
  have finalMem : final.mem = (s.mem.writeSize .q (start.place.frameStart + 8#64)
      (s.mem.readSize .q (start.place.frameStart + 8#64) + s.regs.rcx)).writeSize .q
      (start.place.frameStart + 16#64) (s.mem.readSize .q (start.place.frameStart + 16#64) - s.regs.rcx) := by
    change a.mem.writeSize .q (a.regs.rsp + 8#64) (a.mem.readSize .q (a.regs.rsp + 8#64) - s.regs.rcx) = _
    rw [sizeAddress, sizeUnchanged, aMem]
  have writable : start.place.scratch ∈ start.place.mutable := by simp [Placement.mutable]
  have aCells : CellFrame start a.mem := by
    rw [aMem]
    exact cells.store entry writable (size := .q) (localOwned entry (offset := 8) (by decide) (by decide)) _
  have finalCells : CellFrame start final.mem := by
    change CellFrame start (a.mem.writeSize .q (a.regs.rsp + 8#64) _)
    rw [sizeAddress]
    exact aCells.store entry writable (size := .q) (localOwned entry (offset := 16) (by decide) (by decide)) _
  have p0 := singleRow (before := s) (after := a) entry adjustmentRows.1 cells pc live live
    (advancePointerStep s live)
  have p1 := singleRow (before := a) (after := final) entry adjustmentRows.2 aCells aPC live live
    (reduceLengthStep a live)
  have obs0 : instructionAccesses consumePointer consumePointer.len s =
      fetchEvent start.place.code 367 4 ++ [⟨.read, start.place.frameStart + 8#64, 8⟩,
        ⟨.write, start.place.frameStart + 8#64, 8⟩] := by
    simp only [consumePointer, instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses, directAddress, Regs.get]
    change ([⟨.fetch, s.rip, 4⟩, ⟨.read, s.regs.rsp + 0#64, 8⟩, ⟨.write, s.regs.rsp + 0#64, 8⟩] :
      List Access) = _
    rw [pc, BitVec.add_zero, stack]
    rfl
  have obs1 : instructionAccesses consumeLength consumeLength.len a =
      fetchEvent start.place.code 371 5 ++ [⟨.read, start.place.frameStart + 16#64, 8⟩,
        ⟨.write, start.place.frameStart + 16#64, 8⟩] := by
    simp only [consumeLength, instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses, directAddress, Regs.get]
    change ([⟨.fetch, a.rip, 5⟩, ⟨.read, a.regs.rsp + 8#64, 8⟩, ⟨.write, a.regs.rsp + 8#64, 8⟩] :
      List Access) = _
    rw [aPC, sizeAddress]
    rfl
  rw [obs0] at p0
  rw [obs1] at p1
  exact ⟨final, p0.append p1, ⟨finalPC, live, finalCells, rfl, rfl, rfl, finalMem⟩⟩

end Snappy.FrameUncompress.X86_64
