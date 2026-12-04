import SnappyProofs.FrameUncompress.X86_64SavedSlots
import SnappyProofs.FrameUncompress.X86_64EntrySchedule
import SnappyProofs.FrameUncompress.X86_64LoopMemory
import SnappyProofs.FrameUncompress.X86_64Refuse

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.GetUncompressedLength.X86_64 (readOtherWord validSubregion)

set_option maxHeartbeats 2000000

private theorem argumentsMemory (s : Cpu) :
    (argumentsFrom s).mem = s.mem.writeSize .q ((allocate s).regs.rsp + 40#64) s.regs.rcx := rfl

set_option maxRecDepth 25000 in
private theorem setupMemory {start : Invocation} (entry : Entry start) :
    (beforeCapacity start.cpu).mem =
      (savedBank start.cpu).mem.writeSize .q (start.place.frameStart + 48#64) start.place.consumed := by
  have stack : (allocate (savedBank start.cpu)).regs.rsp + 40#64 = start.place.frameStart + 48#64 := by
    rw [stackAllocated entry, BitVec.add_assoc] <;> rfl
  let bank := savedBank start.cpu
  have pointer : bank.regs.rcx = start.place.consumed := entry.consumedArg
  exact (argumentsMemory bank).trans
    ((congrArg (fun a => bank.mem.writeSize .q a bank.regs.rcx) stack).trans
      (congrArg (bank.mem.writeSize .q (start.place.frameStart + 48#64)) pointer))

set_option maxRecDepth 25000 in
private theorem setupSlots {start : Invocation} (entry : Entry start) : SaveSlots start (beforeCapacity start.cpu).mem := by
  let s := initialSlots entry
  rw [setupMemory entry]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (readOtherWord _ (localWordsApart entry (l := 64) (r := 48) (by decide) (by decide) (by decide))).trans s.r15
  · exact (readOtherWord _ (localWordsApart entry (l := 72) (r := 48) (by decide) (by decide) (by decide))).trans s.r14
  · exact (readOtherWord _ (localWordsApart entry (l := 80) (r := 48) (by decide) (by decide) (by decide))).trans s.r13
  · exact (readOtherWord _ (localWordsApart entry (l := 88) (r := 48) (by decide) (by decide) (by decide))).trans s.r12
  · exact (readOtherWord _ (localWordsApart entry (l := 96) (r := 48) (by decide) (by decide) (by decide))).trans s.rbp
  · exact (readOtherWord _ (localWordsApart entry (l := 104) (r := 48) (by decide) (by decide) (by decide))).trans s.rbx

set_option maxRecDepth 25000 in
private theorem setupLoopMemory {start : Invocation} (entry : Entry start) :
    LoopMemory start (beforeCapacity start.cpu).mem ByteArray.empty := by
  have values := argumentValues entry
  have capFit : start.place.outputBytes.contains start.place.output 8 := by
    change start.place.output.toNat ≤ start.place.output.toNat ∧
      start.place.output.toNat + 8 ≤ start.place.output.toNat + max 8 start.place.capacity
    exact ⟨Nat.le_refl _, Nat.add_le_add_left (Nat.le_max_left _ _) _⟩
  have out := entry.mutableValid (region := start.place.outputBytes) (by simp [Placement.mutable])
  have apart := (List.pairwise_cons.mp entry.disjointOwned).1 start.place.outputBytes (by simp)
  have atConsumed := values.consumed
  rw [values.stack, BitVec.add_assoc] at atConsumed
  refine ⟨values.original.cells, setupSlots entry, atConsumed, values.original.read out apart (size := .q) capFit, ?_⟩
  intro i within
  change i < 0 at within
  omega

set_option maxRecDepth 25000 in
private theorem enteredCapacity {start : Invocation} (entry : Entry start) :
    ∃ ready, Path start.place.code (entryEvents start) start.cpu ready ∧
      CapacityAt start (beforeCapacity start.cpu) ready := by
  obtain ⟨argument, _, argumentPC⟩ := argumentReplay entry
  obtain ⟨ready, gate, gated⟩ := capacityReplay entry (argumentValues entry) argumentPC
  have joined := argument.append gate
  rw [entry.stackArg] at joined
  exact ⟨ready, joined, gated⟩

set_option maxRecDepth 25000 in
theorem enterLoop {start : Invocation} (entry : Entry start)
    (enough : 24 + start.place.length ≤ start.place.capacity) :
    ∃ final, Path start.place.code (entryEvents start ++ acceptedEvents start.place) start.cpu final ∧
      LoopCursor start final 0 ByteArray.empty := by
  obtain ⟨ready, prefixPath, gated⟩ := enteredCapacity entry
  obtain ⟨final, loop, values, memory, _⟩ := acceptedLoop entry (argumentValues entry) gated enough
  refine ⟨final, prefixPath.append loop, ⟨values.pc, values.live,
    ⟨values.data, values.size, values.target, values.output, values.usedValue, values.producedValue, values.stack⟩,
    memory.symm ▸ setupLoopMemory entry, Nat.zero_le _, Nat.zero_le _, enough⟩⟩

set_option maxRecDepth 25000 in
private theorem denyAfterCapacity {start : Invocation} (entry : Entry start) {ready : Cpu}
    (front : Path start.place.code (entryEvents start) start.cpu ready)
    (atCapacityExit : ready.rip = start.place.code + 505#64) (live : ready.ms = none)
    (stack : ready.regs.rsp = start.place.frameStart + 8#64)
    (loopMemory : LoopMemory start ready.mem ByteArray.empty) :
    ∃ final, Path start.place.code (entryEvents start ++ refusalEvents start.place.code .capacity)
      start.cpu final ∧ final.rip = start.place.code + 552#64 ∧ final.ms = none ∧
      final.regs.rsp = start.place.frameStart + 8#64 ∧ final.regs.rax = 1#64 ∧
      LoopMemory start final.mem ByteArray.empty := by
  obtain ⟨final, refused, pc, status, afterStack, mem, _, running⟩ :=
    refuseAt entry .capacity atCapacityExit live loopMemory.frame
  exact ⟨final, front.append refused, pc, running, afterStack.trans stack, status, mem.symm ▸ loopMemory⟩

private theorem capacityStack {start : Invocation} {before ready : Cpu}
    (gated : CapacityAt start before ready)
    (stack : before.regs.rsp = start.place.frameStart + 8#64) :
    ready.regs.rsp = start.place.frameStart + 8#64 := by
  rw [gated.regs]
  exact stack

private theorem capacityRefusal {start : Invocation} {before ready : Cpu}
    (gated : CapacityAt start before ready) (short : start.place.capacity < 24 + start.place.length) :
    ready.rip = start.place.code + 505#64 := by
  rw [gated.pc, ite_eq_left short]

private theorem capacityMemory {start : Invocation} {before ready : Cpu}
    (gated : CapacityAt start before ready) (memory : LoopMemory start before.mem ByteArray.empty) :
    LoopMemory start ready.mem ByteArray.empty := by
  rw [gated.memory]
  exact memory

set_option maxRecDepth 25000 in
theorem refuseEntry {start : Invocation} (entry : Entry start)
    (short : start.place.capacity < 24 + start.place.length) :
    ∃ final, Path start.place.code (entryEvents start ++ refusalEvents start.place.code .capacity)
      start.cpu final ∧ final.rip = start.place.code + 552#64 ∧ final.ms = none ∧
      final.regs.rsp = start.place.frameStart + 8#64 ∧ final.regs.rax = 1#64 ∧
      LoopMemory start final.mem ByteArray.empty := by
  obtain ⟨ready, front, gated⟩ := enteredCapacity entry
  exact denyAfterCapacity entry front (capacityRefusal gated short) gated.live
    (capacityStack gated (argumentValues entry).stack)
    (capacityMemory gated (setupLoopMemory entry))

end Snappy.FrameUncompress.X86_64
