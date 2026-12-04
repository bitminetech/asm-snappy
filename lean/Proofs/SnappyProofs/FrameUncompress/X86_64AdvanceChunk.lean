import SnappyProofs.FrameUncompress.X86_64ControlRows

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)

def addFromStack (dest : GPR) (offset : Val) (length : Nat) : Instr :=
  ⟨.bin .add .q (.reg dest) (.mem (direct .rsp offset)), length⟩

def addedFromStack (s : Cpu) (dest : GPR) (offset : Val) (length : Nat) : Cpu :=
  let operand := s.mem.readSize .q (s.regs.rsp + offset)
  move (s.setFlags (Flags.add .q (s.regs.get dest) operand s.flags)) length .q dest
    (s.regs.get dest + operand)

set_option linter.unusedSimpArgs false in
theorem addFromStackStep (s : Cpu) (live : s.ms = none) (dest : GPR) (offset : Val) (length : Nat) :
    step (addFromStack dest offset length) s = addedFromStack s dest offset length := by
  have unlocked : (direct .rsp offset).lock = false := rfl
  simp [addFromStack, addedFromStack, move, step, Cpu.stopped, live, unlocked, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.readMem, directAddress, Regs.get, Flags.addResult]

def addImmediate (s : Cpu) (dest : GPR) (value : Val) (length : Nat) : Cpu :=
  move (s.setFlags (Flags.add .q (s.regs.get dest) value s.flags)) length .q dest (s.regs.get dest + value)

set_option linter.unusedSimpArgs false in
theorem addImmediateStep (s : Cpu) (live : s.ms = none) (dest : GPR) (value : Val) (length : Nat) :
    step ⟨.bin .add .q (.reg dest) (.imm value), length⟩ s = addImmediate s dest value length := by
  simp [addImmediate, move, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Flags.addResult]

set_option maxRecDepth 25000 in
private theorem advanceRows :
    CheckedRow 460 (addFromStack .r15 48 5) ∧
    CheckedRow 465 ⟨.bin .add .q (.reg .r15) (.imm 4), 4⟩ ∧
    CheckedRow 469 ⟨.jmp (.rel (-410#64)), 5⟩ := by decide +kernel

def advanceChunkEvents (p : Placement) : List (List Access) :=
  [fetchEvent p.code 460 5 ++ [⟨.read, p.frameStart + 56#64, 8⟩],
    fetchEvent p.code 465 4, fetchEvent p.code 469 5]

set_option maxRecDepth 25000 in
theorem advanceChunkReplay {start : Invocation} (entry : Entry start) {s : Cpu} {used size : Nat}
    (pc : s.rip = start.place.code + 460#64) (live : s.ms = none) (memory : CellFrame start s.mem)
    (stack : s.regs.rsp = start.place.frameStart + 8#64) (input : s.regs.r15 = BitVec.ofNat 64 used)
    (count : s.mem.readSize .q (start.place.frameStart + 56#64) = BitVec.ofNat 64 size) :
    ∃ final, Path start.place.code (advanceChunkEvents start.place) s final ∧
      final.rip = start.place.code + 64#64 ∧ final.ms = none ∧ final.mem = s.mem ∧
      final.regs = s.regs.set .r15 (BitVec.ofNat 64 (used + 4 + size)) := by
  let a := addedFromStack s .r15 48 5
  let b := addImmediate a .r15 4 4
  let final := b.setRip (start.place.code + 64#64)
  have aPC : a.rip = start.place.code + 465#64 := by
    change s.rip + 5#64 = _
    rw [pc, BitVec.add_assoc] <;> rfl
  have bPC : b.rip = start.place.code + 469#64 := by
    change a.rip + 4#64 = _
    rw [aPC, BitVec.add_assoc] <;> rfl
  have address : s.regs.rsp + 48#64 = start.place.frameStart + 56#64 := by
    rw [stack, BitVec.add_assoc] <;> rfl
  have p0 := singleRow (before := s) (after := a) entry advanceRows.1 memory pc live live
    (addFromStackStep s live .r15 48 5)
  have p1 := fetchOnlyRow (before := a) (after := b) entry advanceRows.2.1 memory aPC live live
    (addImmediateStep a live .r15 4 4) rfl
  have p2 := jumpRow entry advanceRows.2.2 bPC live memory
    (show BitVec.ofNat 64 (469 + 5) + (-410#64) = 64#64 by decide +kernel) (by decide : 64 < 567)
  have observed : instructionAccesses (addFromStack .r15 48 5) (addFromStack .r15 48 5).len s =
      fetchEvent start.place.code 460 5 ++ [⟨.read, start.place.frameStart + 56#64, 8⟩] := by
    simp only [addFromStack, instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses, directAddress, Regs.get]
    change ([⟨.fetch, s.rip, 5⟩, ⟨.read, s.regs.rsp + 48#64, 8⟩] : List Access) = _
    rw [pc, address]
    rfl
  rw [observed] at p0
  refine ⟨final, p0.append (p1.append p2), rfl, live, rfl, ?_⟩
  change b.regs = _
  have first : a.regs.r15 = s.regs.r15 + s.mem.readSize .q (s.regs.rsp + 48#64) := rfl
  have number : a.regs.r15 + 4#64 = BitVec.ofNat 64 (used + 4 + size) := by
    rw [first, address, count, input, BitVec.ofNat_add, BitVec.ofNat_add]
    ac_rfl
  change a.regs.set .r15 (a.regs.r15 + 4#64) = _
  rw [number]
  simp only [a, addedFromStack, move, Cpu.setReg, Cpu.setRip, Regs.set]
  rfl

end Snappy.FrameUncompress.X86_64
