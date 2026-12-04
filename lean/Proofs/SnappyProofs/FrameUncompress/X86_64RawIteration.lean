import SnappyProofs.FrameUncompress.X86_64RawGate

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)

def CopyWidth.dataEvents (width : CopyWidth) (base source target : Val) : List (List Access) :=
  [fetchEvent base width.loadPC 3 ++ [⟨.read, source, width.size.bytes⟩],
    fetchEvent base (width.loadPC + 3) width.save.len ++ [⟨.write, target, width.size.bytes⟩]]

def CopyWidth.iterationEvents (width : CopyWidth) (base source target : Val) : List (List Access) :=
  width.guardEvents base ++ width.dataEvents base source target ++ width.advanceEvents base

theorem CopyWidth.copiedMemory (width : CopyWidth) (s : Cpu) :
    (width.copied s).mem = s.mem.writeSize width.size s.regs.rdx (s.mem.readSize width.size s.regs.rsi) := by
  cases width <;> rfl

theorem CopyWidth.copiedReads (width : CopyWidth) (s : Cpu) (i : Nat) (fits : i < width.size.bytes) :
    (width.copied s).mem.read (s.regs.rdx + BitVec.ofNat 64 i) =
      s.mem.read (s.regs.rsi + BitVec.ofNat 64 i) := by
  rw [width.copiedMemory]
  exact Snappy.UncompressBlock.X86_64.read_copyN fits (by cases width <;> decide)

private theorem copyDataTrace {start : Invocation} (entry : Entry start) (width : CopyWidth) {s : Cpu}
    (pc : s.rip = start.place.code + BitVec.ofNat 64 width.loadPC) (live : s.ms = none)
    (memory : CellFrame start s.mem) :
    Path start.place.code (width.dataEvents start.place.code s.regs.rsi s.regs.rdx) s (width.copied s) := by
  have trace := replayCopyRows entry width live pc memory
  have writePC : (width.loaded s).rip = start.place.code + BitVec.ofNat 64 (width.loadPC + 3) := by
    change s.rip + BitVec.ofNat 64 3 = _
    rw [pc, BitVec.add_assoc, BitVec.ofNat_add]
  cases width
  · have loadEvent : instructionAccesses (CopyWidth.load .word) (CopyWidth.load .word).len s =
        fetchEvent start.place.code 256 3 ++ [⟨.read, s.regs.rsi, 8⟩] := by
      simp only [CopyWidth.load, instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses,
        List.append_nil, directAddress, Regs.get]
      change ([⟨.fetch, s.rip, 3⟩, ⟨.read, s.regs.rsi + 0#64, 8⟩] : List Access) = _
      rw [pc, BitVec.add_zero]
      rfl
    have saveEvent : instructionAccesses (CopyWidth.save .word) (CopyWidth.save .word).len (CopyWidth.loaded .word s) =
        fetchEvent start.place.code 259 3 ++ [⟨.write, s.regs.rdx, 8⟩] := by
      simp only [CopyWidth.save, instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses, List.append_nil, directAddress, Regs.get]
      change ([⟨.fetch, (CopyWidth.loaded .word s).rip, 3⟩, ⟨.write, s.regs.rdx + 0#64, 8⟩] : List Access) = _
      rw [writePC, BitVec.add_zero]
      rfl
    rw [loadEvent, saveEvent] at trace
    exact trace
  · have loadEvent : instructionAccesses (CopyWidth.load .byte) (CopyWidth.load .byte).len s =
        fetchEvent start.place.code 281 3 ++ [⟨.read, s.regs.rsi, 1⟩] := by
      simp only [CopyWidth.load, instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses, List.append_nil, directAddress, Regs.get]
      change ([⟨.fetch, s.rip, 3⟩, ⟨.read, s.regs.rsi + 0#64, 1⟩] : List Access) = _
      rw [pc, BitVec.add_zero]
      rfl
    have saveEvent : instructionAccesses (CopyWidth.save .byte) (CopyWidth.save .byte).len (CopyWidth.loaded .byte s) =
        fetchEvent start.place.code 284 2 ++ [⟨.write, s.regs.rdx, 1⟩] := by
      simp only [CopyWidth.save, instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses, List.append_nil, directAddress, Regs.get]
      change ([⟨.fetch, (CopyWidth.loaded .byte s).rip, 2⟩, ⟨.write, s.regs.rdx + 0#64, 1⟩] : List Access) = _
      rw [writePC, BitVec.add_zero]
      rfl
    rw [loadEvent, saveEvent] at trace
    exact trace

structure CopyIteration (width : CopyWidth) (start : Invocation) (before after : Cpu) : Prop where
  pc : after.rip = start.place.code + BitVec.ofNat 64 width.guardPC
  live : after.ms = none
  frame : CellFrame start after.mem
  memory : after.mem = before.mem.writeSize width.size before.regs.rdx (before.mem.readSize width.size before.regs.rsi)
  source : after.regs.rsi = before.regs.rsi + width.stepAmount
  target : after.regs.rdx = before.regs.rdx + width.stepAmount
  remaining : after.regs.rdi = before.regs.rdi - width.stepAmount
  keep : ∀ r : GPR, r ≠ .rax → r ≠ .rsi → r ≠ .rdx → r ≠ .rdi →
    after.regs.get r = before.regs.get r

set_option maxRecDepth 28000 in
set_option maxHeartbeats 8000000 in
theorem replayCopyIteration {start : Invocation} (entry : Entry start) (width : CopyWidth) {s : Cpu}
    (pc : s.rip = start.place.code + BitVec.ofNat 64 width.guardPC) (live : s.ms = none)
    (memory : CellFrame start s.mem) (enough : width.size.bytes ≤ s.regs.rdi.toNat)
    (dest : start.place.outputBytes.contains s.regs.rdx width.size.bytes) :
    ∃ final, Path start.place.code (width.iterationEvents start.place.code s.regs.rsi s.regs.rdx) s final ∧
      CopyIteration width start s final := by
  obtain ⟨openCopy, gate, openPC, regs, mem, running⟩ := replayCopyGate entry width pc live memory
  have nonempty : ¬width.tooSmall s := by
    unfold CopyWidth.tooSmall
    omega
  have rowPC : openCopy.rip = start.place.code + BitVec.ofNat 64 width.loadPC := by
    rw [openPC, ite_eq_right nonempty]
  let copied := width.copied openCopy
  have copiedPC : copied.rip = start.place.code + BitVec.ofNat 64 width.advancePC := by
    have ticks : width.loadPC + 3 + width.save.len = width.advancePC := by cases width <;> rfl
    change openCopy.rip + BitVec.ofNat 64 3 + BitVec.ofNat 64 width.save.len = _
    rw [rowPC, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc, ticks]
  have copiedMem : copied.mem = s.mem.writeSize width.size s.regs.rdx (s.mem.readSize width.size s.regs.rsi) := by
    change (width.copied openCopy).mem = _
    rw [width.copiedMemory, mem, regs]
  have granted : start.place.outputBytes ∈ start.place.mutable := by simp [Placement.mutable]
  have copiedFrame : CellFrame start copied.mem := by
    rw [copiedMem]
    exact memory.store entry granted dest _
  have copy := copyDataTrace entry width rowPC running (mem.symm ▸ memory)
  have src : openCopy.regs.rsi = s.regs.rsi := congrArg Regs.rsi regs
  have dst : openCopy.regs.rdx = s.regs.rdx := congrArg Regs.rdx regs
  rw [src, dst] at copy
  have alive : copied.ms = none := by cases width <;> exact running
  obtain ⟨final, advance, finalPC, finalRegs, finalMem, finalLive⟩ :=
    replayCopyAdvance entry width copiedPC alive copiedFrame
  refine ⟨final, ?_, ⟨finalPC, finalLive, finalMem.symm ▸ copiedFrame, finalMem.trans copiedMem, ?_, ?_, ?_, ?_⟩⟩
  · exact (gate.append copy).append advance
  · rw [finalRegs]
    change copied.regs.rsi + width.stepAmount = _
    have pointer : copied.regs.rsi = openCopy.regs.rsi := by cases width <;> rfl
    rw [pointer, src]
  · rw [finalRegs]
    change copied.regs.rdx + width.stepAmount = _
    have pointer : copied.regs.rdx = openCopy.regs.rdx := by cases width <;> rfl
    rw [pointer, dst]
  · rw [finalRegs]
    change copied.regs.rdi - width.stepAmount = _
    have remaining : copied.regs.rdi = openCopy.regs.rdi := by cases width <;> rfl
    rw [remaining, regs]
  · intro r notRax notSource notOutput notCount
    rw [finalRegs, ← regs]
    cases width <;> cases r <;> first | contradiction | rfl

end Snappy.FrameUncompress.X86_64
