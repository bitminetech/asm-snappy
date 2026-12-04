import SnappyProofs.Compress.ARM64Loop
import SnappyProofs.Compress.ARM64Publish
import SnappyProofs.Compress.ARM64Front

namespace Snappy.Compress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.CompressBlock.ARM64 (spanBytes spanBytes_eq_of_cells)
open Snappy.GetUncompressedLength.ARM64 (StackSaved StackReadable stackRegisters epilogue
  epilogue_link epilogue_stack epilogue_registers)

structure ReturnedABI (start : Invocation) (s : State) : Prop where
  pc : s.pc = start.cpu.readReg64 .lr
  sp : s.sp = start.cpu.sp
  preserved : ∀ i : Fin stackRegisters.length, s.readReg64 stackRegisters[i] = start.cpu.readReg64 stackRegisters[i]

theorem finish_saved {start : Invocation} (entry : Entry start) {s : State}
    (pc : s.pc = restoreEntry start.cpu.pc) (live : s.status = .Running)
    (frame : s.sp = (frameRegion start).base) (memory : MemoryKept start s.mem)
    (saved : StackSaved start.cpu s.mem) (readable : StackReadable s.mem (frameRegion start).base) :
    ∃ trace, WrapperSteps start.cpu.pc 7 trace s (epilogue s) ∧ ReturnedABI start (epilogue s) ∧
      trace = stackEpilogue start.cpu.pc (frameRegion start).base := by
  obtain ⟨_, actual, traceEq⟩ := replay_epilogue (memory.wrapper_image entry) live pc (stackAlignedAt entry frame)
    (frame.symm ▸ readable)
  exact ⟨_, actual, ⟨epilogue_link frame saved, epilogue_stack frame, epilogue_registers frame saved⟩, traceEq.trans (congrArg (stackEpilogue start.cpu.pc) frame)⟩

theorem MemoryKept.capacity {start : Invocation} (entry : Entry start) {m : Memory}
    (kept : MemoryKept start m) :
    m.read64 start.place.target.base = start.cpu.mem.read64 start.place.target.base := by
  apply read64_same_cells
  intro i offset
  exact kept.cells _ (entry.targetHeader_immutable ⟨i, offset, rfl⟩)

structure Success (start : Invocation) (s : State) (encoded : List UInt8) : Prop where
  status : s.readReg64 .x0 = 0#64
  running : s.status = .Running
  offset : s.mem.read64 (start.place.target.base + 8#64) = 24#64
  length : s.mem.read64 (start.place.target.base + 16#64) = BitVec.ofNat 64 (bodyBytes start encoded).length
  bytes : spanBytes s.mem (outputBody start) (bodyBytes start encoded).length = bodyBytes start encoded
  fits : (bodyBytes start encoded).length ≤ SnappyReference.blockBound start.place.input.size
  refines : EthLib.Networking.Snappy.decompressToArray (bodyBytes start encoded) = .ok start.place.input
  memory : MemoryKept start s.mem
  abi : ReturnedABI start s

set_option maxHeartbeats 3500000 in
theorem replay_success {start : Invocation} (entry : Entry start) {s : State} {encoded : List UInt8}
    (loop : LoopDone start s encoded)
    (count : start.place.input.size ≤ EthLib.Networking.Snappy.maxUncompressedLength)
    (capacity : SnappyReference.byteListHeaderSize + SnappyReference.blockBound start.place.input.size ≤
      start.place.outputCapacity) :
    ∃ after trace, WrapperSteps start.cpu.pc 14 trace s after ∧ Success start after encoded ∧
      trace = publishSchedule start.cpu.pc (frameRegion start).base start.place.target.base ++
        stackEpilogue start.cpu.pc (frameRegion start).base := by
  have room := loop.size
  unfold SnappyReference.byteListHeaderSize at capacity
  have header : 24 ≤ start.place.outputCapacity := by omega
  have slot : s.mem.canRead (blockCursorSlot s) 8 = true := by
    rw [blockCursorSlot, loop.stack]
    exact loop.stackRead 96 (by decide)
  have canOutput (off : Nat) (lower : 8 ≤ off) (fits : off + 8 ≤ start.place.outputCapacity) :
      s.mem.canWrite (start.place.target.base + BitVec.ofNat 64 off) 8 = true :=
    (allPerm_eq loop.memory.permissions _ _ _).trans (entry.outputWrite off 8 lower fits)
  have separate (i : Fin Image.arm64Words.length) (j : Nat) (lane : j < 4) (k : Nat) (width : k < 16) :
      start.cpu.pc + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j ≠
        s.readReg64 .x22 + 8#64 + BitVec.ofNat 64 k := by
    rw [loop.target]
    exact entry.wrapper_not_written (.inr (.inr (CapacityByte.nested (by decide : 8 ≤ 8) header width))) i lane
  obtain ⟨published, _, publication, result, publishedTrace⟩ := replay_publish (loop.memory.wrapper_image entry) loop.running loop.pc
    (stackAlignedAt entry loop.stack) slot (by rw [loop.target]; exact canOutput 8 (by decide) (by omega))
    (by rw [loop.target]; exact canOutput 16 (by decide) (by omega)) separate
  let size := BitVec.ofNat 64 (bodyBytes start encoded).length
  have serializedSize : s.mem.read64 (blockCursorSlot s) - s.readReg64 .x22 - 24#64 = size := by
    rw [loop.cursor, loop.target, BitVec.ofNat_add]
    dsimp [size]
    bv_omega
  have memory : published.mem = (s.mem.write64 (start.place.target.base + 8#64) 24#64).write64
      (start.place.target.base + 16#64) size := by
    rw [result.mem, serializedSize, loop.target]
  have kept : MemoryKept start published.mem := by
    rw [memory]
    exact (loop.memory.store .X64 _ _ (fun i within => .inr (.inr
      (CapacityByte.nested (by decide : 8 ≤ 8) (show 8 + 8 ≤ start.place.outputCapacity by omega) within)))).store
      .X64 _ _ (fun i within => .inr (.inr
      (CapacityByte.nested (by decide : 8 ≤ 16) (show 16 + 8 ≤ start.place.outputCapacity by omega) within)))
  have readable : StackReadable published.mem (frameRegion start).base := by
    intro off inside
    rw [memory]
    exact write64_keeps_readable _ _ _ _ _ (write64_keeps_readable _ _ _ _ _ (loop.stackRead off inside))
  have saved : StackSaved start.cpu published.mem := by
    rw [memory]
    have apart (off : Nat) (lower : 8 ≤ off) (upper : off + 8 ≤ start.place.outputCapacity) :
        ∀ i < 96, ∀ j < 8, (frameRegion start).base + BitVec.ofNat 64 i ≠
          start.place.target.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j := by
      intro i hi j hj same
      exact RegionByte.separate entry.frame_valid entry.target_valid (entry.stackSeparate _ (by simp))
        ⟨i, by change i < 128; omega, rfl⟩
        (same.symm ▸ CapacityByte.inRegion entry.capacityFits (CapacityByte.nested lower upper hj))
    exact (loop.saved.writeOutput _ _ (apart 8 (by decide) (by omega))).writeOutput _ _
      (apart 16 (by decide) (by omega))
  obtain ⟨_, restores, abi, restoreTrace⟩ := finish_saved entry result.pc (result.live.trans loop.running)
    (result.stack.trans loop.stack) kept saved readable
  refine ⟨epilogue published, _, publication.append restores, ⟨result.success, result.live.trans loop.running,
    ?_, ?_, ?_, loop.size, ?_, kept, abi⟩, ?_⟩
  · change published.mem.read64 (start.place.target.base + 8#64) = 24#64
    rw [memory, write64_read64_outside, write64_read64_same]
    intro i hi j hj equal
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at equal
    have h := congrArg BitVec.toNat ((BitVec.add_right_inj start.place.target.base).mp equal)
    change (8 + i) % 2 ^ 64 = (16 + j) % 2 ^ 64 at h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega
  · change published.mem.read64 (start.place.target.base + 16#64) = size
    rw [memory, write64_read64_same]
  · change spanBytes published.mem (outputBody start) (bodyBytes start encoded).length = _
    apply Eq.trans _ loop.payload
    apply spanBytes_eq_of_cells
    intro i inside
    have distinct (off : Nat) (small : off ≤ 16) :
        ∀ j < 8, outputBody start + BitVec.ofNat 64 i ≠
          start.place.target.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j := by
      intro j hj eq
      unfold outputBody at eq
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add] at eq
      have equal := congrArg BitVec.toNat ((BitVec.add_right_inj start.place.target.base).mp eq)
      have target := entry.target_valid
      unfold Snappy.ReadLength.ARM64.Region.valid at target
      have advertised := entry.capacityFits
      change (24 + i) % 2 ^ 64 = (off + j) % 2 ^ 64 at equal
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at equal
      omega
    rw [memory, write64_cells_outside _ _ _ _ (distinct 16 (by decide)),
      write64_cells_outside _ _ _ _ (distinct 8 (by decide))]
  · exact loop.reference.whole count
  · rw [publishedTrace, restoreTrace, loop.target, loop.stack]

end Snappy.Compress.ARM64
