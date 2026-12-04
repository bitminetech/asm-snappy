import SnappyProofs.FrameUncompress.X86_64Arguments
import SnappyProofs.GetUncompressedLength.X86_64Stack

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Region containsOffset)
open Snappy.GetUncompressedLength.X86_64 (readSize_writeSize_q)

structure ArgumentValues (start : Invocation) (cpu : Cpu) : Prop where
  data : cpu.regs.rbx = start.place.data
  size : cpu.regs.r12.toNat = start.place.bytes.size
  requested : cpu.regs.r13.toNat = start.place.length
  target : cpu.regs.r14 = start.place.output
  consumed : cpu.mem.readSize .q (cpu.regs.rsp + 40#64) = start.place.consumed
  remaining : cpu.regs.rax.toNat = start.place.capacity
  stack : cpu.regs.rsp = start.place.frameStart + 8#64
  running : cpu.ms = none
  original : StackFrame start cpu.mem

private theorem borrowedWord {start : Invocation} (entry : Entry start) {m : Mem} (frame : StackFrame start m)
    {region : Region} (borrowed : region ∈ start.place.borrowed) {offset : Nat} (fits : offset + 8 ≤ region.size) :
    m.readSize .q (region.base + BitVec.ofNat 64 offset) =
      start.cpu.mem.readSize .q (region.base + BitVec.ofNat 64 offset) := by
  have valid := entry.borrowedValid borrowed
  have apart := entry.disjointWrites start.place.scratch (by simp [Placement.mutable]) region
    (List.mem_append_right _ borrowed)
  exact frame.read valid apart (containsOffset valid fits (by decide))

set_option maxRecDepth 23000 in
set_option maxHeartbeats 8500000 in
private theorem readArgumentValues {start : Invocation} (entry : Entry start) (bank : Cpu)
    (saved : StackFrame start bank.mem) (completed : StackFrame start (argumentsFrom bank).mem)
    (inputReg : bank.regs.rdi = start.place.input) (wantedReg : bank.regs.rsi = start.place.wanted)
    (outputReg : bank.regs.rdx = start.place.output) (usedReg : bank.regs.rcx = start.place.consumed)
    (stack : (allocate bank).regs.rsp = start.place.frameStart + 8#64) (live : bank.ms = none) :
    ArgumentValues start (argumentsFrom bank) := by
  have input : start.place.inputHeader ∈ start.place.borrowed := by simp [Placement.borrowed]
  have requested : start.place.wantedWord ∈ start.place.borrowed := by simp [Placement.borrowed]
  have startWord := borrowedWord entry saved input (offset := 8) (by change 8 + 8 ≤ 24; decide)
  have countWord := borrowedWord entry saved input (offset := 16) (by change 16 + 8 ≤ 24; decide)
  have wantedWord := borrowedWord entry saved requested (offset := 0) (by change 0 + 8 ≤ 8; decide)
  have separate := (List.pairwise_cons.mp entry.disjointOwned).1 start.place.outputBytes (by simp)
  have output : start.place.outputBytes ∈ start.place.mutable := by simp [Placement.mutable]
  have valid := entry.mutableValid output
  have capFits : 0 + 8 ≤ start.place.outputBytes.size := by
    change 8 ≤ max 8 start.place.capacity
    exact Nat.le_max_left _ _
  have capacity := completed.read valid separate (size := .q) (containsOffset valid capFits (by decide))
  change (argumentsFrom bank).mem.readSize .q (start.place.output + 0#64) = _ at capacity
  simp only [BitVec.add_zero, Placement.outputBytes] at capacity
  refine ⟨?_, ?_, ?_, outputReg, ?_, ?_, stack, live, completed⟩
  · change bank.regs.rdi + bank.mem.readSize .q (bank.regs.rdi + 8#64) = _
    rw [inputReg]
    change bank.mem.readSize .q (start.place.input + 8#64) = _ at startWord
    rw [startWord]
    exact entry.offsetWord
  · change (bank.mem.readSize .q (bank.regs.rdi + 16#64)).toNat = _
    change bank.mem.readSize .q (start.place.input + 16#64) = _ at countWord
    rw [inputReg, countWord]
    exact entry.sizeWord
  · change (bank.mem.readSize .q bank.regs.rsi).toNat = _
    change bank.mem.readSize .q (start.place.wanted + 0#64) = _ at wantedWord
    simp only [BitVec.add_zero, Placement.wantedWord] at wantedWord
    rw [wantedReg, wantedWord]
    exact entry.wantedWord
  · let savedAddr := (argumentsFrom bank).regs.rsp + 40#64
    change (bank.mem.writeSize .q savedAddr bank.regs.rcx).readSize .q savedAddr = _
    rw [readSize_writeSize_q]
    exact usedReg
  · change ((argumentsFrom bank).mem.readSize .q bank.regs.rdx).toNat = _
    rw [outputReg, capacity]
    exact entry.capacityWord

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem argumentValues {start : Invocation} (entry : Entry start) : ArgumentValues start (beforeCapacity start.cpu) := by
  have saved := (saveRegisters entry).2.1
  have completed := (argumentReplay entry).2.1
  let bank := savedBank start.cpu
  have input : bank.regs.rdi = start.place.input := entry.inputArg
  have wanted : bank.regs.rsi = start.place.wanted := entry.wantedArg
  have output : bank.regs.rdx = start.place.output := entry.outputArg
  have used : bank.regs.rcx = start.place.consumed := entry.consumedArg
  have live : bank.ms = none := entry.running
  exact readArgumentValues entry bank saved completed input wanted output used (stackAllocated entry) live

end Snappy.FrameUncompress.X86_64
