import SnappyProofs.Compress.ARM64Prelude
import SnappyProofs.Compress.ARM64Input
import SnappyProofs.Compress.ARM64Memory

namespace Snappy.Compress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.GetUncompressedLength.ARM64 (prelude prelude_placement StackSaved StackReadable stackStores
  prelude_stack_stores stored_stack_cells_outside stackStores_aligned storeStack_permissions storeStack_stillReadable
  prelude_saved)
open Snappy.ReadLength.ARM64 (Region)

structure FrontState (start : Invocation) (s : State) : Prop where
  mem : s.mem = (prelude start.cpu).mem
  running : s.status = .Running
  sp : s.sp = (frameRegion start).base
  data : s.readReg64 .x19 = start.place.source.base
  size : (s.readReg64 .x20).toNat = start.place.input.size
  scratch : s.readReg64 .x21 = start.place.scratch.base
  target : s.readReg64 .x22 = start.place.target.base

theorem FrontState.transport {start : Invocation} {s t : State} (live : FrontState start s)
    (memory : t.mem = s.mem) (running : t.status = s.status) (stack : t.sp = s.sp)
    (data : t.readReg64 .x19 = s.readReg64 .x19) (size : t.readReg64 .x20 = s.readReg64 .x20)
    (scratch : t.readReg64 .x21 = s.readReg64 .x21) (target : t.readReg64 .x22 = s.readReg64 .x22) :
    FrontState start t :=
  ⟨memory.trans live.mem, running.trans live.running, stack.trans live.sp, data.trans live.data,
    (congrArg BitVec.toNat size).trans live.size, scratch.trans live.scratch, target.trans live.target⟩

theorem prelude_outside {start : Invocation} (address : Addr) (outside : ¬RegionByte (frameRegion start) address) :
    (prelude start.cpu).mem.cells address = start.cpu.mem.cells address := by
  rw [prelude_stack_stores]
  refine stored_stack_cells_outside _ _ _ _ ?_
  intro item membership i hi eq
  have bounds := stackStores_aligned start.cpu item membership
  apply outside
  refine ⟨item.1 + i, by unfold frameRegion; dsimp; omega, ?_⟩
  simpa only [frameRegion, BitVec.add_assoc, ← BitVec.ofNat_add] using eq

theorem prelude_memory (start : Invocation) : MemoryKept start (prelude start.cpu).mem where
  permissions a := by
    rw [prelude_stack_stores]
    exact storeStack_permissions _ _ _ a
  cells a outside := prelude_outside a (fun inside => outside (.inl inside))

theorem FrontState.memory {start : Invocation} {s : State} (live : FrontState start s) :
    MemoryKept start s.mem := live.mem.symm ▸ prelude_memory start

theorem FrontState.saved {start : Invocation} {s : State} (live : FrontState start s) :
    StackSaved start.cpu s.mem := live.mem.symm ▸ prelude_saved start.cpu

theorem FrontState.stack_read {start : Invocation} {s : State} (live : FrontState start s) (entry : Entry start) :
    StackReadable s.mem (frameRegion start).base := by
  intro offset within
  rw [live.mem, prelude_stack_stores]
  exact storeStack_stillReadable _ _ _ _ _ (entry.stackRead offset within)

theorem read64_same_cells (m n : Memory) (address : Addr)
    (same : ∀ i < 8, m.cells (address + BitVec.ofNat 64 i) = n.cells (address + BitVec.ofNat 64 i)) :
    m.read64 address = n.read64 address := by
  simp only [Memory.read64, Memory.read8, same 0 (by decide), same 1 (by decide), same 2 (by decide),
    same 3 (by decide), same 4 (by decide), same 5 (by decide), same 6 (by decide), same 7 (by decide)]

set_option maxHeartbeats 3000000 in
theorem replay_front {start : Invocation} (entry : Entry start) :
    ∃ ready trace, WrapperSteps start.cpu.pc 12 trace start.cpu ready ∧
      ready.pc = start.cpu.pc + 48#64 ∧ FrontState start ready ∧
        trace = stackPrelude start.cpu.pc start.cpu.sp ++ inputSchedule start.cpu.pc start.place.sourceHeader := by
  let entered := prelude start.cpu
  obtain ⟨_, head, image, stackTrace⟩ := replay_prelude entry.wrappers entry.running rfl entry.stackAligned
    entry.frame_alignment entry.stack_code entry.stackWrite
  have pc : entered.pc = start.cpu.pc + 28#64 := by
    simp [entered, prelude, Snappy.GetUncompressedLength.ARM64.savePreserved,
      Snappy.GetUncompressedLength.ARM64.saveSites, Snappy.GetUncompressedLength.ARM64.SaveSite.save,
      Snappy.GetUncompressedLength.ARM64.frameState, Snappy.GetUncompressedLength.ARM64.reservedState,
      State.advancePC, State.setMem, State.writeReg64, BitVec.add_assoc]
  have args : entered.readReg64 .x0 = start.place.sourceHeader ∧
      entered.readReg64 .x1 = start.place.scratch.base ∧ entered.readReg64 .x2 = start.place.target.base := by
    exact ⟨entry.inputArgument, entry.scratchArgument, entry.outputArgument⟩
  have offset := (prelude_memory start).borrow_read entry (r := inputHeader start.place) (by simp [borrowed])
    8 8 (by change 8 + 8 ≤ 24; decide) entry.offsetReadable
  have length := (prelude_memory start).borrow_read entry (r := inputHeader start.place) (by simp [borrowed])
    16 8 (by change 16 + 8 ≤ 24; decide) entry.countReadable
  obtain ⟨ready, _, inputs, readyPC, source, size, scratch, target, memory, stack, live, _, inputTrace⟩ :=
    replay_input (s := entered) image entry.running pc
      (by simpa only [inputPointer, args.1, inputHeader] using offset) (by simpa only [inputPointer, args.1, inputHeader] using length)
  have offsetWord := read64_same_cells entered.mem start.cpu.mem (start.place.sourceHeader + 8#64)
    ((prelude_memory start).borrow_window entry (r := inputHeader start.place) (by simp [borrowed]) 8 8
      (by change 8 + 8 ≤ 24; decide))
  have sizeWord := read64_same_cells entered.mem start.cpu.mem (start.place.sourceHeader + 16#64)
    ((prelude_memory start).borrow_window entry (r := inputHeader start.place) (by simp [borrowed]) 16 8
      (by change 16 + 8 ≤ 24; decide))
  refine ⟨ready, _, head.append inputs, readyPC, ⟨memory, live.trans entry.running, stack,
    ?_, ?_, scratch.trans args.2.1, target.trans args.2.2⟩, ?_⟩
  · rw [source, inputSource, inputOffset, inputPointer, args.1, offsetWord]
    exact entry.sourcePointer
  · rw [size, inputSize, inputPointer, args.1, sizeWord]
    exact entry.sourceCount
  · rw [stackTrace, inputTrace, inputPointer, args.1]


end Snappy.Compress.ARM64
