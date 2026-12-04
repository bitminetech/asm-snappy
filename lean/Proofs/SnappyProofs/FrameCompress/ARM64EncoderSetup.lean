import SnappyProofs.FrameCompress.ARM64BlockGrant
import SnappyProofs.FrameCompress.ARM64PreambleEffects
import SnappyProofs.FrameCompress.ARM64BlockArguments

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.GetUncompressedLength.ARM64 (StackReadable disjointOffsets)
open Snappy.CompressBlock.ARM64 (callSource callCount callOutput)

structure PreambleEntry (start : Invocation) (cpu : State) (position width : Nat) : Prop where
  pc : cpu.pc = start.place.code + 196#64
  image : Loaded start.place.code cpu.mem
  running : cpu.status = .Running
  frame : cpu.sp = stackFloor start.cpu
  stack : StackReadable cpu.mem cpu.sp
  span : cpu.mem.read64 (spanAt cpu) = sourceOffset start.place position
  count : cpu.mem.read64 (spanAt cpu + 8#64) = BitVec.ofNat 64 width
  size : cpu.readReg64 .x25 = BitVec.ofNat 64 width
  table : cpu.readReg64 .x21 = start.place.scratch.base
  buffer : cpu.readReg64 .x26 = start.place.scratch.base + BitVec.ofNat 64 blockOffset
  maximum : width ≤ 65536
  fits : position + width ≤ start.place.input.size
  capacity : scratchBytes ≤ start.place.scratchCapacity
  immutable : Protected start cpu.mem

structure PreparedEncoder (start : Invocation) (before ready : State) (position width : Nat) : Prop where
  grants : ChunkEncoderReady start ready position width (Snappy.FrameCompress.preamble width).length
  sameFrame : ready.sp = before.sp
  memory : ready.mem =
    (writePreambleBytes before.mem (start.place.scratch.base + BitVec.ofNat 64 blockOffset) (Snappy.FrameCompress.preamble width)).write64
      (blockCursorSlot before)
      (start.place.scratch.base + BitVec.ofNat 64 (blockOffset + (Snappy.FrameCompress.preamble width).length))
  registers : ∀ i : BitVec 5, 19 ≤ i.toNat → i ≠ 30#5 →
    ready.readReg64 (.gpr i) = before.readReg64 (.gpr i)

set_option maxHeartbeats 10000000 in
theorem prepare_chunk_encoder_observed {start : Invocation} {cpu : State} {position width : Nat}
    (entry : Entry start) (chunk : PreambleEntry start cpu position width) :
    ∃ ready count, LocalPath start.place.code count (Schedule.encoder start.place.code (stackFloor start.cpu)
      (start.place.scratch.base + BitVec.ofNat 64 blockOffset) width) cpu ready ∧ count ≤ 25 ∧
      PreparedEncoder start cpu ready position width := by
  obtain ⟨encoding, setup, encodingPC, encodingCursor, encodingCount, encodingMem, encodingSP, encodingLive, setupRegs⟩ :=
    replay_varint_setup_observed chunk.image chunk.running chunk.pc
  have encodingImage : Loaded start.place.code encoding.mem := encodingMem ▸ chunk.image
  have n : (encoding.readReg64 .x12).toNat = width := by
    rw [encodingCount, chunk.size, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := chunk.maximum; omega)
  have scratchStart : encoding.readReg64 .x11 = start.place.scratch.base + BitVec.ofNat 64 blockOffset :=
    encodingCursor.trans chunk.buffer
  have enough : blockOffset + 3 ≤ start.place.scratchCapacity := by
    have cap := chunk.capacity
    change 109272 ≤ start.place.scratchCapacity at cap
    change 32776 + 3 ≤ start.place.scratchCapacity
    omega
  have scratchFits := entry.scratchFits
  have grants : encoding.mem.canWrite (encoding.readReg64 .x11) 3 = true := by
    rw [encodingMem, scratchStart]
    unfold Memory.canWrite
    rw [allPerm_eq chunk.immutable.permissions]
    exact canWrite_slice entry.scratchWrite blockOffset 3 enough
  have separate : ∀ (site : Fin Image.arm64Words.length) lane, lane < 4 → ∀ i < 3,
      start.place.code + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 lane ≠
        encoding.readReg64 .x11 + BitVec.ofNat 64 i := by
    intro site lane small i room
    have atSite : site.val < 120 := site.isLt
    rw [scratchStart, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Ne.symm (disjointOffsets (entry.region_valid start.place.scratch (by simp))
      (entry.region_valid (wrapperRegion start.place) (by simp [borrowed, executable]))
      (entry.scratchSeparate (wrapperRegion start.place) (by simp [borrowed, executable]))
      (i := blockOffset + i) (j := 4 * site.val + lane) (by omega) (by change _ < 480; omega))
  obtain ⟨encoded, groupTicks, varint, varintBound, written⟩ := replay_varint_loop_observed 3
    (by rw [n]; have := chunk.maximum; omega) (by decide) encodingImage
    (encodingLive.trans chunk.running) encodingPC grants separate
  let bytes := Snappy.FrameCompress.preamble width
  have bytesFits : bytes.length ≤ 3 := Snappy.FrameCompress.preamble_size width chunk.maximum
  have cursor : encoded.readReg64 .x11 = start.place.scratch.base + BitVec.ofNat 64 (blockOffset + bytes.length) := by
    rw [written.output, n, scratchStart, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have mem : encoded.mem = writePreambleBytes cpu.mem (start.place.scratch.base + BitVec.ofNat 64 blockOffset) bytes := by
    rw [written.mem, encodingMem, scratchStart, n]
    rfl
  have stack := written.sp.trans (encodingSP.trans chunk.frame)
  have run := written.live.trans (encodingLive.trans chunk.running)
  have kept : Protected start encoded.mem := by
    rw [mem]
    exact chunk.immutable.preamble entry start.place.scratch (entry.region_valid start.place.scratch (by simp))
      (fun r member => entry.scratchSeparate r (List.mem_append_left _ member)) blockOffset bytes (by omega)
  have frameByte (i : Nat) (inside : i < 128) :
      encoded.mem.cells (cpu.sp + BitVec.ofNat 64 i) = cpu.mem.cells (cpu.sp + BitVec.ofNat 64 i) := by
    rw [mem]
    apply writePreambleBytes_outside
    intro j h
    rw [chunk.frame, BitVec.add_assoc start.place.scratch.base, ← BitVec.ofNat_add]
    exact disjointOffsets (entry.region_valid (frameRegion start) (by simp))
      (entry.region_valid start.place.scratch (by simp)) (entry.stackSeparate start.place.scratch (by simp))
      (i := i) (j := blockOffset + j) inside (by omega)
  have accessible : StackReadable encoded.mem encoded.sp := by
    rw [written.sp, encodingSP]
    intro i fits
    apply readable_of_window (fun a => (kept.permissions a).trans (chunk.immutable.permissions a).symm)
    · intro j inside
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact frameByte (i + j) (by omega)
    · exact chunk.stack i fits
  have writable : encoded.mem.canWrite (blockCursorSlot encoded) 8 = true := by
    rw [blockCursorSlot, stack]
    unfold Memory.canWrite
    rw [allPerm_eq kept.permissions]
    exact entry.stackWrite 120 (by decide)
  obtain ⟨prepared, setCursor, atArgs, memory, sp, running, sameRegs⟩ :=
    replay_cursor_slot_observed written.image run written.pc (entry.frame_sp_aligned stack) writable
  have preparedCode : Loaded start.place.code prepared.mem := by
    rw [memory, blockCursorSlot, stack]
    apply written.image.write64
    intro site lane small i within
    rw [BitVec.add_assoc (stackFloor start.cpu)]
    change _ ≠ stackFloor start.cpu + (BitVec.ofNat 64 120 + BitVec.ofNat 64 i)
    rw [← BitVec.ofNat_add]
    exact entry.code_stack_separate site lane small (120 + i) (by omega)
  obtain ⟨ready, callArgs, call⟩ := replay_block_arguments_observed preparedCode (running.trans run) atArgs
  have readySP := call.stack.trans (sp.trans stack)
  have readyKept : Protected start ready.mem := by
    rw [call.mem, memory, blockCursorSlot, stack]
    exact kept.store entry (frameRegion start) (entry.region_valid (frameRegion start) (by simp))
      (fun r member => entry.stackSeparate r (List.mem_append_left _ member)) 120 .X64 (by change 120 + 8 ≤ 128; decide) _
  have argsRead : StackReadable ready.mem ready.sp := by
    rw [call.mem, call.stack, memory, sp]
    intro i fits
    exact write64_keeps_readable _ _ _ _ _ (accessible i fits)
  have originalTable : prepared.readReg64 .x21 = cpu.readReg64 .x21 := by
    have sameTable : prepared.readReg64 .x21 = encoded.readReg64 .x21 := by
      simp [State.readReg64, sameRegs]
    exact sameTable.trans ((written.registers 21 (by decide) (by decide) (by decide)).trans
      (setupRegs 21 (by decide) (by decide)))
  have seenTable : ready.readReg64 .x1 = start.place.scratch.base + 8#64 := by
    rw [call.table, originalTable, chunk.table]
  have spanWord (offset : Nat) (fits : offset + 8 ≤ 128) :
      encoded.mem.read64 (cpu.sp + BitVec.ofNat 64 offset) = cpu.mem.read64 (cpu.sp + BitVec.ofNat 64 offset) := by
    apply read64_eq_of_cells
    intro i inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact frameByte (offset + i) (by omega)
  have low : callSource ready = sourceOffset start.place position := by
    unfold callSource
    rw [call.span, call.mem, memory, spanAt, blockCursorSlot, sp, written.sp, encodingSP, write64_read64_outside]
    · exact (spanWord 96 (by decide)).trans chunk.span
    · intro i hi j hj same
      have values := congrArg BitVec.toNat ((BitVec.add_right_inj cpu.sp).mp
        (by simpa only [BitVec.add_assoc] using same))
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at values
      omega
  have high : callCount ready = width := by
    unfold callCount
    rw [call.span, call.mem, memory, spanAt, blockCursorSlot, sp, written.sp, encodingSP, BitVec.add_assoc,
      show 96#64 + 8#64 = 104#64 from rfl, write64_read64_outside]
    · have saved := spanWord 104 (by decide)
      rw [saved]
      have count := chunk.count
      unfold spanAt at count
      rw [BitVec.add_assoc] at count
      rw [show 96#64 + 8#64 = 104#64 from rfl] at count
      rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := chunk.maximum; omega)]
    · intro i hi j hj same
      have values := congrArg BitVec.toNat ((BitVec.add_right_inj cpu.sp).mp
        (by simpa only [BitVec.add_assoc] using same))
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at values
      omega
  have out : callOutput ready = start.place.scratch.base + BitVec.ofNat 64 (blockOffset + bytes.length) := by
    unfold callOutput
    rw [call.cursor, call.mem, memory]
    simp only [blockCursorSlot, sp, write64_read64_same]
    exact cursor
  have cursorSlot : blockCursorSlot encoded = stackFloor start.cpu + 120#64 := by
    rw [blockCursorSlot, stack]
  rw [scratchStart, n] at varint
  rw [cursorSlot] at setCursor
  refine ⟨ready, 2 + groupTicks + 1 + 4, ((setup.append varint).append setCursor).append callArgs,
    by omega, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact ⟨readySP, call.live.trans (running.trans run), by rw [call.span, spanAt, call.stack], seenTable,
      by rw [call.cursor, blockCursorSlot, call.stack], call.pc, call.link, argsRead, low, high,
      out, chunk.maximum, bytesFits, chunk.fits, chunk.capacity, readyKept⟩
  · exact call.stack.trans (sp.trans (written.sp.trans encodingSP))
  · rw [call.mem, memory, mem, blockCursorSlot, written.sp, encodingSP, cursor]
    rfl
  · intro i preserved other
    rw [call.registers i (by bv_omega) (by bv_omega) (by bv_omega) other]
    have same : prepared.readReg64 (.gpr i) = encoded.readReg64 (.gpr i) := by
      simp [State.readReg64, sameRegs]
    exact same.trans ((written.registers i (by bv_omega) (by bv_omega) (by bv_omega)).trans
      (setupRegs i (by bv_omega) (by bv_omega)))

theorem prepare_chunk_encoder {start : Invocation} {cpu : State} {position width : Nat}
    (entry : Entry start) (chunk : PreambleEntry start cpu position width) :
    ∃ ready count trace, LocalPath start.place.code count trace cpu ready ∧ count ≤ 25 ∧
      PreparedEncoder start cpu ready position width := by
  obtain ⟨ready, count, path, bound, fields⟩ := prepare_chunk_encoder_observed entry chunk
  exact ⟨ready, count, _, path, bound, fields⟩

end Snappy.FrameCompress.ARM64
