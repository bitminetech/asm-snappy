import SnappyProofs.Uncompress.X86_64Expected
import SnappyProofs.Uncompress.X86_64Ready
import SnappyProofs.Uncompress.X86_64RestoreReplay

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access CallState)
open Snappy.GetUncompressedLength.X86_64 (sameMachineFrame)

private theorem status_frame (cpu : Cpu) (live : cpu.ms = none) :
    sameMachineFrame cpu (step tooSmallStatus cpu) := by
  simp [sameMachineFrame, tooSmallStatus, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.set]

structure AtRestore (start : Invocation) (cpu : Cpu) : Prop where
  running : cpu.ms = none
  pc : cpu.rip = start.place.code + 137#64
  stack : cpu.regs.rsp = start.place.slot 8
  image : ImageLoaded start.place.code cpu.mem
  saved : cpu.mem.readSize .q (start.place.slot 40) = start.cpu.regs.rbx
  link : cpu.mem.readSize .q (start.place.slot 48) = returnAddress start
  frame : sameMachineFrame start.cpu cpu

structure Returned (start : Invocation) (before : Cpu) (finish : Cpu) : Prop where
  replay : Path start.place.code (restoreTrace start.place.code (start.place.slot 8)) before finish
  running : finish.ms = none
  abi : ABI start {start with cpu := finish}
  effects : Effects start {start with cpu := finish}
  status : finish.regs.rax = before.regs.rax
  memory : finish.mem = before.mem

theorem restore_to_caller {start : Invocation} {cpu : Cpu} (entry : Entry start) (shape : AtRestore start cpu) :
    Returned start cpu (restored cpu) := by
  have returnWord : cpu.mem.readSize .q (cpu.regs.rsp + 40#64) = returnAddress start := by
    rw [shape.stack, slot_add start.place 8 40, shape.link]
  have target : canonical (cpu.mem.readSize .q (cpu.regs.rsp + 40#64)) = true := by
    rw [returnWord]
    exact entry.returnCanonical
  have replay := replay_restore shape.running shape.pc shape.image target
  rw [shape.stack] at replay
  obtain ⟨running, pc, sp, saved, status, memory⟩ := restoration_effect cpu shape.running target
  have finishedStack : (restored cpu).regs.rsp = start.cpu.regs.rsp + 8#64 := by
    rw [sp, shape.stack, entry.stackArg, slot_add start.place 8 48, slot_add start.place 48 8]
  have finishedBX : (restored cpu).regs.rbx = start.cpu.regs.rbx := by
    rw [saved, shape.stack, slot_add start.place 8 32, shape.saved]
  obtain ⟨bp, r12, r13, r14, r15, dir, xmm, mmx, csr, fs, gs⟩ :=
    shape.frame.trans (restoration_machine_frame cpu shape.running target)
  exact ⟨replay, running, ⟨pc.trans returnWord, finishedStack, finishedBX, bp, r12, r13, r14, r15, dir⟩,
    ⟨rfl, xmm, mmx, csr, fs, gs⟩, status, memory⟩

def refusalTrace (start : Invocation) (status : SnappyReference.Refusal) : List (List Access) :=
  (if status = .bufferTooSmall then [[⟨.fetch, start.place.code + 132#64, 5⟩]] else []) ++
    restoreTrace start.place.code (start.place.slot 8)

structure RefusalEnd (start : Invocation) (before : Cpu) (status : SnappyReference.Refusal) : Prop where
  trace : ∃ final rows, Path start.place.code rows before final ∧
    final.ms = none ∧ ABI start {start with cpu := final} ∧ Effects start {start with cpu := final} ∧
    final.regs.rax = BitVec.ofNat 64 status.status ∧ final.mem = before.mem ∧ rows.length ≤ 4 ∧
    rows = refusalTrace start status

theorem finish_corrupt {start : Invocation} {mid : CallState} {cpu : Cpu} {count trace guardTrace}
    (entry : Entry start) (reader : ReadTransition start mid count trace)
    (guard : GuardRun start mid cpu guardTrace) (pc : cpu.rip = start.place.code + 137#64)
    (status : cpu.regs.rax = 2#64) : RefusalEnd start cpu .corrupt := by
  have image : ImageLoaded start.place.code cpu.mem := guard.memory.symm ▸ readerKeepsImage entry reader.reference
  have saved := guard.memory.symm ▸ savedWord entry reader.reference
  have link := guard.memory.symm ▸ returnWord entry reader.reference
  have frame := (reader_machine_frame entry reader).trans guard.frame
  have returned := restore_to_caller entry ⟨guard.running, pc, guard.stack, image, saved, link, frame⟩
  exact ⟨⟨_, _, returned.replay, returned.running, returned.abi, returned.effects,
    returned.status.trans status, returned.memory, by change 3 ≤ 4; decide, rfl⟩⟩

theorem finish_short {start : Invocation} {mid : CallState} {cpu : Cpu} {count trace guardTrace}
    (entry : Entry start) (reader : ReadTransition start mid count trace)
    (guard : GuardRun start mid cpu guardTrace) (pc : cpu.rip = start.place.code + 132#64) :
    RefusalEnd start cpu .bufferTooSmall := by
  have image : ImageLoaded start.place.code cpu.mem := guard.memory.symm ▸ readerKeepsImage entry reader.reference
  obtain ⟨set, live, atRestore, stack, status, memory⟩ := replay_short_status guard.running pc image
  let before := step tooSmallStatus cpu
  have finalMemory : before.mem = mid.cpu.mem := memory.trans guard.memory
  have saved := finalMemory.symm ▸ savedWord entry reader.reference
  have link := finalMemory.symm ▸ returnWord entry reader.reference
  have frame := ((reader_machine_frame entry reader).trans guard.frame).trans (status_frame cpu guard.running)
  have returned := restore_to_caller entry ⟨live, atRestore, stack.trans guard.stack,
    memory.symm ▸ image, saved, link, frame⟩
  exact ⟨⟨_, _, set.append returned.replay, returned.running, returned.abi, returned.effects,
    returned.status.trans status, returned.memory.trans memory, by change 4 ≤ 4; decide, rfl⟩⟩

end Snappy.Uncompress.X86_64
