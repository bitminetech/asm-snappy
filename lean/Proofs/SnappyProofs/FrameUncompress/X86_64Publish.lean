import SnappyProofs.FrameUncompress.X86_64ReaderEntry
import SnappyProofs.FrameUncompress.X86_64CapacityPath

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access containsOffset)

private def loadConsumed : Instr := ⟨.mov .q (.reg .rax) (.mem (direct .rsp 40)), 5⟩
private def writeConsumed : Instr := ⟨.mov .q (.mem (direct .rax)) (.reg .r15), 3⟩
private def writeDataOffset : Instr := ⟨.mov .q (.mem (direct .r14 8)) (.imm 24), 8⟩
private def writeDataLength : Instr := ⟨.mov .q (.mem (direct .r14 16)) (.reg .r13), 4⟩
private def publishStatus : Instr := zeroIndex .rax
private def pushExit : Instr := ⟨.jmp (.rel 54), 2⟩

set_option maxRecDepth 25000 in
private theorem publishRows : CheckedRow 474 loadConsumed ∧ CheckedRow 479 writeConsumed ∧
    CheckedRow 482 writeDataOffset ∧ CheckedRow 490 writeDataLength ∧
    CheckedRow 494 publishStatus ∧ CheckedRow 496 pushExit := by decide +kernel

set_option linter.unusedSimpArgs false in
private theorem writeOffsetStep (s : Cpu) (live : s.ms = none) :
    step writeDataOffset s = store s 8 .q (s.regs.r14 + 8#64) 24#64 := by
  have unlocked : (direct .r14 8#64).lock = false := rfl
  simp [writeDataOffset, step, Cpu.stopped, live, unlocked, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.writeMem, store, directAddress, Cpu.setRip, Regs.get]

def publishEvents (p : Placement) : List (List Access) :=
  [fetchEvent p.code 474 5 ++ [⟨.read, p.frameStart + 48#64, 8⟩],
    fetchEvent p.code 479 3 ++ [⟨.write, p.consumed, 8⟩],
    fetchEvent p.code 482 8 ++ [⟨.write, p.output + 8#64, 8⟩],
    fetchEvent p.code 490 4 ++ [⟨.write, p.output + 16#64, 8⟩],
    fetchEvent p.code 494 2, fetchEvent p.code 496 2]

def publishMemory (p : Placement) (m : Mem) (used : Val) (length : Val) : Mem :=
  ((m.writeSize .q p.consumed used).writeSize .q (p.output + 8#64) 24#64).writeSize .q (p.output + 16#64) length

structure PublishReady (start : Invocation) (s : Cpu) : Prop where
  atPC : s.rip = start.place.code + 474#64
  live : s.ms = none
  memory : CellFrame start s.mem
  stack : s.regs.rsp = start.place.frameStart + 8#64
  address : s.mem.readSize .q (start.place.frameStart + 48#64) = start.place.consumed
  output : s.regs.r14 = start.place.output
  capacity : 24 + start.place.length ≤ start.place.capacity

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem replayPublish {start : Invocation} (entry : Entry start) {s : Cpu} (ready : PublishReady start s) :
    ∃ final, Path start.place.code (publishEvents start.place) s final ∧
      final.rip = start.place.code + 552#64 ∧ final.ms = none ∧ final.regs.rax = 0#64 ∧
      final.mem = publishMemory start.place s.mem s.regs.r15 s.regs.r13 ∧ CellFrame start final.mem ∧
      final.regs.rsp = start.place.frameStart + 8#64 := by
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := publishRows
  let a := move s 5 .q .rax start.place.consumed
  let b := store a 3 .q start.place.consumed s.regs.r15
  let c := store b 8 .q (start.place.output + 8#64) 24#64
  let d := store c 4 .q (start.place.output + 16#64) s.regs.r13
  let e := step publishStatus d
  let final := e.setRip (start.place.code + 552#64)
  have atSlot : s.regs.rsp + 40#64 = start.place.frameStart + 48#64 := by
    rw [ready.stack, BitVec.add_assoc] <;> rfl
  have aPC : a.rip = start.place.code + 479#64 := by
    change s.rip + 5#64 = _
    rw [ready.atPC, BitVec.add_assoc] <;> rfl
  have bPC : b.rip = start.place.code + 482#64 := by
    change a.rip + 3#64 = _
    rw [aPC, BitVec.add_assoc] <;> rfl
  have cPC : c.rip = start.place.code + 490#64 := by
    change b.rip + 8#64 = _
    rw [bPC, BitVec.add_assoc] <;> rfl
  have dPC : d.rip = start.place.code + 494#64 := by
    change c.rip + 4#64 = _
    rw [cPC, BitVec.add_assoc] <;> rfl
  have used : start.place.consumedWord ∈ start.place.mutable := by simp [Placement.mutable]
  have output : start.place.outputBytes ∈ start.place.mutable := by simp [Placement.mutable]
  have ownsU : start.place.consumedWord.contains start.place.consumed 8 := by
    have inside := containsOffset (entry.mutableValid used) (offset := 0) (width := 8) (by change 0 + 8 ≤ 8; decide) (by decide)
    simpa only [BitVec.add_zero, Placement.consumedWord] using inside
  have enough := ready.capacity
  have bound : start.place.capacity ≤ start.place.outputBytes.size := Nat.le_max_right _ _
  have ownsO := containsOffset (entry.mutableValid output) (offset := 8) (width := 8) (by omega) (by decide)
  have ownsL := containsOffset (entry.mutableValid output) (offset := 16) (width := 8) (by omega) (by decide)
  have afterB : CellFrame start b.mem := ready.memory.store entry used (size := .q) ownsU s.regs.r15
  have afterC : CellFrame start c.mem := afterB.store entry output (size := .q) ownsO 24#64
  have afterD : CellFrame start d.mem := afterC.store entry output (size := .q) ownsL s.regs.r13
  have aStep : step loadConsumed s = a := by
    have h := loadDirect s ready.live .q .rax .rsp 40 5
    change step loadConsumed s = move s 5 .q .rax (s.mem.readSize .q (s.regs.rsp + 40#64)) at h
    rw [atSlot, ready.address] at h
    exact h
  have consumedArg : a.regs.rax = start.place.consumed := rfl
  have bStep : step writeConsumed a = b := by
    have h := storeWord a ready.live .rax .r15 0 3
    change step writeConsumed a = store a 3 .q (a.regs.rax + 0#64) s.regs.r15 at h
    rw [consumedArg, BitVec.add_zero] at h
    exact h
  have cStep : step writeDataOffset b = c := by
    rw [writeOffsetStep b ready.live]
    change store b 8 .q (s.regs.r14 + 8#64) 24#64 = _
    rw [ready.output]
  have dStep : step writeDataLength c = d := by
    have h := storeWord c ready.live .r14 .r13 16 4
    change step writeDataLength c = store c 4 .q (s.regs.r14 + 16#64) s.regs.r13 at h
    rw [ready.output] at h
    exact h
  obtain ⟨eStatus, eMem, eLive⟩ := zeroIndexEffect d ready.live .rax
  have ePC : e.rip = start.place.code + 496#64 := by
    have dLive : d.ms = none := ready.live
    have stepPC : (step publishStatus d).rip = d.rip + 2#64 := by
      simp [publishStatus, zeroIndex, step, Cpu.stopped, dLive, Cpu.setRip, Cpu.setReg,
        Cpu.setFlags, Cpu.undefBit, Cpu.writeOperand, wellFormed2, Operand.isMem]
    change e.rip = _ at stepPC
    rw [stepPC, dPC, BitVec.add_assoc] <;> rfl
  have p0 := singleRow (before := s) (after := a) entry r0 ready.memory ready.atPC ready.live ready.live aStep
  have p1 := singleRow (before := a) (after := b) entry r1 ready.memory aPC ready.live ready.live bStep
  have p2 := singleRow (before := b) (after := c) entry r2 afterB bPC ready.live ready.live cStep
  have p3 := singleRow (before := c) (after := d) entry r3 afterC cPC ready.live ready.live dStep
  have p4 := fetchOnlyRow (before := d) (after := e) entry r4 afterD dPC ready.live eLive rfl rfl
  have p5 := jumpRow entry r5 ePC eLive (eMem.symm ▸ afterD)
    (show BitVec.ofNat 64 (496 + 2) + 54 = 552#64 by decide +kernel) (by decide : 552 < 567)
  have obs0 : instructionAccesses loadConsumed loadConsumed.len s =
      fetchEvent start.place.code 474 5 ++ [⟨.read, start.place.frameStart + 48#64, 8⟩] := by
    simp only [loadConsumed, instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses, List.append_nil, directAddress, Regs.get]
    change ([⟨.fetch, s.rip, 5⟩, ⟨.read, s.regs.rsp + 40#64, 8⟩] : List Access) = _
    rw [ready.atPC, atSlot]
    rfl
  have obs1 : instructionAccesses writeConsumed writeConsumed.len a =
      fetchEvent start.place.code 479 3 ++ [⟨.write, start.place.consumed, 8⟩] := by
    simp only [writeConsumed, instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses, List.append_nil, directAddress, Regs.get]
    change ([⟨.fetch, a.rip, 3⟩, ⟨.write, a.regs.rax + 0#64, 8⟩] : List Access) = _
    rw [aPC, consumedArg, BitVec.add_zero]
    rfl
  have obs2 : instructionAccesses writeDataOffset writeDataOffset.len b =
      fetchEvent start.place.code 482 8 ++ [⟨.write, start.place.output + 8#64, 8⟩] := by
    simp only [writeDataOffset, instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses, List.append_nil, directAddress, Regs.get]
    change ([⟨.fetch, b.rip, 8⟩, ⟨.write, s.regs.r14 + 8#64, 8⟩] : List Access) = _
    rw [bPC, ready.output]
    rfl
  have obs3 : instructionAccesses writeDataLength writeDataLength.len c =
      fetchEvent start.place.code 490 4 ++ [⟨.write, start.place.output + 16#64, 8⟩] := by
    simp only [writeDataLength, instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses, List.append_nil, directAddress, Regs.get]
    change ([⟨.fetch, c.rip, 4⟩, ⟨.write, s.regs.r14 + 16#64, 8⟩] : List Access) = _
    rw [cPC, ready.output]
    rfl
  rw [obs0] at p0
  rw [obs1] at p1
  rw [obs2] at p2
  rw [obs3] at p3
  have finalStack : final.regs.rsp = s.regs.rsp := by
    have dLive : d.ms = none := ready.live
    change (step publishStatus d).regs.rsp = _
    simp [publishStatus, zeroIndex, step, Cpu.stopped, dLive, Cpu.setRip, Cpu.setReg,
      Cpu.setFlags, Cpu.undefBit, Cpu.writeOperand, wellFormed2, Operand.isMem, Regs.set]
    rfl
  exact ⟨final, p0.append (p1.append (p2.append (p3.append (p4.append p5)))), rfl, eLive, eStatus, eMem,
    eMem.symm ▸ afterD, finalStack.trans ready.stack⟩

end Snappy.FrameUncompress.X86_64
