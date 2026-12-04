import SnappyProofs.Compress.ARM64LoopState
import SnappyProofs.Compress.ARM64Start
import SnappyProofs.Compress.ARM64Front
import SnappyProofs.Compress.ARM64PrefixEffects
import EthLib.Networking.Proofs.Encoding.Varint

namespace Snappy.Compress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open EthLib.Networking.Proofs.Encoding.Varint (length_encodeAux_le)
open Snappy.CompressBlock.ARM64 (spanBytes spanBytes_eq_of_cells)

theorem prefix_length (start : Invocation) : (prefixBytes start).length ≤ 5 :=
  length_encodeAux_le _ _

def initializationSchedule (start : Invocation) : List Access :=
  fetches start.cpu.pc [112, 116] ++ varintSchedule start.cpu.pc (outputBody start) (prefixBytes start) ++
    [fetchAt start.cpu.pc 148, writesAt ((frameRegion start).base + 96#64) 8, fetchAt start.cpu.pc 152]

set_option maxHeartbeats 3500000 in
theorem replay_loop_start {start : Invocation} (entry : Entry start) {s : State}
    (front : FrontState start s) (pc : s.pc = start.cpu.pc + 112#64)
    (inputFits : start.place.input.size < 2 ^ 32)
    (capacity : SnappyReference.byteListHeaderSize + SnappyReference.blockBound start.place.input.size ≤
      start.place.outputCapacity) :
    ∃ ready count trace, count ≤ 34 ∧ WrapperSteps start.cpu.pc count trace s ready ∧ LoopState start ready 0 [] ∧
      trace = initializationSchedule start := by
  obtain ⟨varint, _, args, atVarint, output, len, mem, sp, live, savedRegs, argTrace⟩ :=
    replay_varint_setup (front.memory.wrapper_image entry) front.running pc
  have count : (varint.readReg64 .x12).toNat = start.place.input.size := by rw [len, front.size]
  have cursor : varint.readReg64 .x11 = outputBody start := by rw [output, front.target, outputBody]
  have cap : 24 + 5 ≤ start.place.outputCapacity := by
    unfold SnappyReference.byteListHeaderSize SnappyReference.blockBound at capacity
    omega
  have write : varint.mem.canWrite (varint.readReg64 .x11) 5 = true := by
    rw [cursor, mem, outputBody]
    exact (allPerm_eq front.memory.permissions _ _ _).trans (entry.outputWrite 24 5 (by decide) cap)
  have apart (site : Fin Image.arm64Words.length) (lane : Nat) (inside : lane < 4) (i : Nat) (room : i < 5) :
      start.cpu.pc + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 lane ≠
        varint.readReg64 .x11 + BitVec.ofNat 64 i := by
    rw [cursor, outputBody]
    exact entry.wrapper_not_written (.inr (.inr (CapacityByte.nested (by decide : 8 ≤ 24) cap room))) site inside
  obtain ⟨cursorSet, steps, _, writeVarint, cost, done, varintTrace⟩ := replay_varint_loop 5
    (by rw [count]; omega) (by decide) (mem.symm ▸ front.memory.wrapper_image entry)
    (live.trans front.running) atVarint write apart
  have byteMem : cursorSet.mem = writePreambleBytes s.mem (outputBody start) (prefixBytes start) := by
    rw [done.mem, mem, cursor, count, prefixBytes]
  have position : cursorSet.readReg64 .x11 =
      start.place.target.base + BitVec.ofNat 64 (24 + (prefixBytes start).length) := by
    rw [done.output, cursor, count, prefixBytes, outputBody, BitVec.ofNat_add, BitVec.add_assoc]
  have frame : cursorSet.sp = (frameRegion start).base := done.sp.trans (sp.trans front.sp)
  have written : MemoryKept start cursorSet.mem := byteMem.symm ▸
    preamble_memory_kept front.memory (prefixBytes start) (by have := prefix_length start; omega)
  have cursorRead : Snappy.GetUncompressedLength.ARM64.StackReadable cursorSet.mem (frameRegion start).base := by
    intro offset within
    rw [byteMem]
    exact preamble_keeps_readable _ _ _ _ _ (front.stack_read entry offset within)
  obtain ⟨ready, _, startLoop, testPC, readyMem, init, readySP, readyLive, readyRegs, initTrace⟩ :=
    replay_start_loop done.image (done.live.trans (live.trans front.running)) done.pc
      (stackAlignedAt entry frame) (frame.symm ▸ written.stack_writable entry) (frame.symm ▸ entry.stack_code)
  have readyFrame : ready.sp = (frameRegion start).base := readySP.trans frame
  have exactMemory : ready.mem = cursorSet.mem.write64 ((frameRegion start).base + 96#64)
      (cursorSet.readReg64 .x11) := by rw [readyMem, blockCursorSlot, frame]
  have prefixRoom := prefix_length start
  have headBytes : spanBytes cursorSet.mem (outputBody start) (prefixBytes start).length = prefixBytes start := by
    rw [byteMem]
    apply List.ext_getElem (by simp [spanBytes])
    intro i hi inside
    simp only [spanBytes, List.getElem_ofFn]
    rw [(writePreambleBytes_at _ _ _ i (by omega) inside).1]
  have preserved : spanBytes ready.mem (outputBody start) (prefixBytes start).length = prefixBytes start := by
    apply Eq.trans _ headBytes
    apply spanBytes_eq_of_cells
    intro i inside
    rw [exactMemory]
    apply write64_cells_outside
    intro j width same
    have out := CapacityByte.nested (r := start.place.target) (offset := 24)
      (by decide) (show 24 + (prefixBytes start).length ≤ start.place.outputCapacity by omega) inside
    exact RegionByte.separate entry.frame_valid entry.target_valid (entry.stackSeparate _ (by simp))
      (same.symm ▸ RegionByte.nested (r := frameRegion start) (width := 8) (offset := 96) (by change 96 + 8 ≤ 128; decide) width)
      (CapacityByte.inRegion entry.capacityFits out)
  have prefixSaved : Snappy.GetUncompressedLength.ARM64.StackSaved start.cpu cursorSet.mem := by
    intro saved
    rw [← front.saved saved]
    apply read64_same_cells
    intro i width
    rw [byteMem]
    apply writePreambleBytes_outside
    intro j inside eq
    have finite : saved.val < 12 := saved.isLt
    have byte := CapacityByte.nested (r := start.place.target) (offset := 24)
      (by decide) (show 24 + (prefixBytes start).length ≤ start.place.outputCapacity by omega) inside
    have frameByte : RegionByte (frameRegion start)
        ((frameRegion start).base + BitVec.ofNat 64 (8 * saved.val) + BitVec.ofNat 64 i) :=
      RegionByte.nested (width := 8) (by unfold frameRegion; dsimp; omega) width
    exact RegionByte.separate entry.frame_valid entry.target_valid (entry.stackSeparate _ (by simp))
      frameByte (eq.symm ▸ CapacityByte.inRegion entry.capacityFits byte)
  have relevant (i : BitVec 5) (cursorReg : i ≠ 11#5) (countReg : i ≠ 12#5)
      (tagReg : i ≠ 13#5) (posReg : i ≠ 23#5) :
      ready.readReg64 (.gpr i) = s.readReg64 (.gpr i) :=
    (readyRegs i posReg).trans ((done.registers i cursorReg countReg tagReg).trans (savedRegs i cursorReg countReg))
  refine ⟨ready, _, _, by omega, (args.append writeVarint).append startLoop, ⟨testPC,
    readyLive.trans (done.live.trans (live.trans front.running)), readyFrame,
    (relevant 19 (by decide) (by decide) (by decide) (by decide)).trans front.data, ?_,
    (relevant 21 (by decide) (by decide) (by decide) (by decide)).trans front.scratch,
    (relevant 22 (by decide) (by decide) (by decide) (by decide)).trans front.target, ?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (congrArg BitVec.toNat (relevant 20 (by decide) (by decide) (by decide) (by decide))).trans front.size
  · rw [init]; rfl
  · rw [blockCursorSlot, readyFrame, exactMemory, write64_read64_same, position]
    simp [bodyBytes]
  · simpa [bodyBytes] using preserved
  · simpa [inputPrefix] using Chunks.nil
  · simpa [bodyBytes, SnappyReference.blockBound] using (show (prefixBytes start).length ≤
      32 + start.place.input.size + start.place.input.size / 6 by omega)
  · intro _
    simpa [bodyBytes] using prefixRoom
  · rw [exactMemory]
    exact written.store .X64 _ _ (stack_store_grant (offset := 96) (width := 8) (by change 96 + 8 ≤ 128; decide))
  · rw [exactMemory]
    exact prefixSaved.writeLocal 96 (by decide) (by decide) (by decide) _
  · intro off within
    rw [exactMemory]
    exact write64_keeps_readable _ _ _ _ _ (cursorRead off within)
  · rw [argTrace, varintTrace, initTrace, cursor, count, initializationSchedule, blockCursorSlot, frame]
    rfl

end Snappy.Compress.ARM64
