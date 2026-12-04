import SnappyProofs.Compress.ARM64LoopState

namespace Snappy.Compress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.GetUncompressedLength.ARM64 (StackSaved StackReadable)
open Snappy.CompressBlock.ARM64 (spanBytes spanBytes_eq_of_cells callCount callInput callSource callOutput tightOutput)

structure ChunkGateState (start : Invocation) (s : State) (consumed count : Nat) (encoded : List UInt8) : Prop where
  pc : s.pc = start.cpu.pc + 180#64
  running : s.status = .Running
  stack : s.sp = (frameRegion start).base
  source : s.readReg64 .x19 = start.place.source.base
  countWord : (s.readReg64 .x20).toNat = start.place.input.size
  scratch : s.readReg64 .x21 = start.place.scratch.base
  target : s.readReg64 .x22 = start.place.target.base
  position : s.readReg64 .x23 = BitVec.ofNat 64 consumed
  length : s.readReg64 .x9 = BitVec.ofNat 64 count
  cursor : s.mem.read64 (blockCursorSlot s) =
    start.place.target.base + BitVec.ofNat 64 (24 + (bodyBytes start encoded).length)
  output : spanBytes s.mem (outputBody start) (bodyBytes start encoded).length = bodyBytes start encoded
  memory : MemoryKept start s.mem
  saved : StackSaved start.cpu s.mem
  stackRead : StackReadable s.mem (frameRegion start).base

structure ChunkReady (start : Invocation) (s : State) (consumed count : Nat) (encoded : List UInt8) : Prop where
  grant : ChunkGrant start s consumed count (bodyBytes start encoded).length
  source : s.readReg64 .x19 = start.place.source.base
  countWord : (s.readReg64 .x20).toNat = start.place.input.size
  scratch : s.readReg64 .x21 = start.place.scratch.base
  target : s.readReg64 .x22 = start.place.target.base
  position : s.readReg64 .x23 = BitVec.ofNat 64 (consumed + count)
  output : spanBytes s.mem (outputBody start) (bodyBytes start encoded).length = bodyBytes start encoded
  saved : StackSaved start.cpu s.mem
  stackRead : StackReadable s.mem (frameRegion start).base

set_option maxHeartbeats 3000000 in
theorem replay_chunk_args {start : Invocation} (entry : Entry start) {s : State} {consumed count : Nat}
    {encoded : List UInt8} (gate : ChunkGateState start s consumed count encoded)
    (subset : consumed + count ≤ start.place.input.size) (small : count ≤ 65536)
    (scratchFits : 32776 ≤ start.place.scratchCapacity)
    (outputFits : 24 + (bodyBytes start encoded).length + tightOutput count ≤ start.place.outputCapacity) :
    ∃ ready trace, WrapperSteps start.cpu.pc 7 trace s ready ∧ ChunkReady start ready consumed count encoded ∧
      trace = [fetchAt start.cpu.pc 180, fetchAt start.cpu.pc 184,
        writesAt ((frameRegion start).base + 104#64) 8, writesAt ((frameRegion start).base + 112#64) 8,
        fetchAt start.cpu.pc 188] ++ fetches start.cpu.pc [192, 196, 200, 204] := by
  have aligned := stackAlignedAt entry gate.stack
  have grants : Snappy.GetUncompressedLength.ARM64.StackWritable s.mem s.sp :=
    gate.stack.symm ▸ gate.memory.stack_writable entry
  have separate : StackCodeSeparate start.cpu.pc s.sp := gate.stack.symm ▸ entry.stack_code
  obtain ⟨span, _, writes, stored, spanTrace⟩ := replay_chunk_span (gate.memory.wrapper_image entry) gate.running
    gate.pc aligned grants separate
  obtain ⟨call, _, args, prepared, argsTrace⟩ := replay_block_arguments stored.image
    (stored.live.trans gate.running) stored.pc
  have frame : call.sp = (frameRegion start).base := prepared.stack.trans (stored.stack.trans gate.stack)
  have descriptor : call.readReg64 .x0 = spanAt call := by
    rw [prepared.span]
    exact congrArg (· + 104#64) prepared.stack.symm
  have cursor : call.readReg64 .x2 = blockCursorSlot call := by
    rw [prepared.cursor]
    exact congrArg (· + 96#64) prepared.stack.symm
  have table : call.readReg64 .x1 = start.place.scratch.base + 8#64 := by
    rw [prepared.table, show span.readReg64 .x21 = s.readReg64 .x21 from stored.registers 21 (by decide) (by decide), gate.scratch]
  have chunkAddr : chunkSource s = start.place.source.base + BitVec.ofNat 64 consumed := by
    rw [chunkSource, gate.source, gate.position]
  have chunkSize : chunkLength s = BitVec.ofNat 64 count := gate.length
  have storedMem : call.mem =
      (s.mem.write64 ((frameRegion start).base + 104#64) (chunkSource s)).write64
        ((frameRegion start).base + 112#64) (chunkLength s) := by
    rw [prepared.mem, stored.mem, spanAt, gate.stack, BitVec.add_assoc]
    rfl
  have priorSlot : call.mem.read64 ((frameRegion start).base + 96#64) =
      s.mem.read64 ((frameRegion start).base + 96#64) := by
    rw [storedMem]
    have away (off : Nat) (right : off = 104 ∨ off = 112) :
        ∀ i < 8, ∀ j < 8, (frameRegion start).base + 96#64 + BitVec.ofNat 64 i ≠
          (frameRegion start).base + BitVec.ofNat 64 off + BitVec.ofNat 64 j := by
      intro i hi j hj
      exact frameSlotAway _ _ _ i j (by omega) (by omega) (by omega)
    rw [write64_read64_outside _ _ _ _ (away 112 (.inr rfl)), write64_read64_outside _ _ _ _ (away 104 (.inl rfl))]
  have src : callSource call = start.place.source.base + BitVec.ofNat 64 consumed := by
    rw [callSource, descriptor, spanAt, frame, storedMem,
      write64_read64_outside _ _ _ _ (fun i hi j hj => frameSlotAway _ 104 112 i j (by omega) (by omega) (by omega)),
      write64_read64_same, chunkAddr]
  have size : callCount call = count := by
    rw [callCount, descriptor, spanAt, frame, BitVec.add_assoc, show 104#64 + 8#64 = 112#64 from rfl,
      storedMem, write64_read64_same, chunkSize, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have dest : callOutput call = start.place.target.base + BitVec.ofNat 64 (24 + (bodyBytes start encoded).length) := by
    rw [callOutput, cursor, blockCursorSlot, frame, priorSlot, ← gate.stack]
    exact gate.cursor
  have stackReadable : StackReadable call.mem (frameRegion start).base := by
    intro offset within
    rw [storedMem]
    apply write64_keeps_readable
    apply write64_keeps_readable
    exact gate.stackRead offset within
  have keep : MemoryKept start call.mem := by
    rw [storedMem]
    exact (gate.memory.store .X64 _ _ (stack_store_grant (s := start) (offset := 104) (width := 8)
      (by change 104 + 8 ≤ 128; decide))).store .X64 _ _
      (stack_store_grant (s := start) (offset := 112) (width := 8) (by change 112 + 8 ≤ 128; decide))
  have saved : StackSaved start.cpu call.mem := by
    rw [storedMem]
    exact (gate.saved.writeLocal 104 (by decide) (by decide) (by decide) _).writeLocal 112
      (by decide) (by decide) (by decide) _
  have keepOut : spanBytes call.mem (outputBody start) (bodyBytes start encoded).length =
      bodyBytes start encoded := by
    apply Eq.trans _ gate.output
    apply spanBytes_eq_of_cells
    intro i within
    rw [storedMem]
    have out := CapacityByte.nested (r := start.place.target) (offset := 24)
      (by decide) (show 24 + (bodyBytes start encoded).length ≤ start.place.outputCapacity by omega) within
    have apart (offset : Nat) (fits : offset + 8 ≤ 128) :
        ∀ j < 8, outputBody start + BitVec.ofNat 64 i ≠
          (frameRegion start).base + BitVec.ofNat 64 offset + BitVec.ofNat 64 j := by
      intro j hj same
      exact RegionByte.separate entry.frame_valid entry.target_valid (entry.stackSeparate _ (by simp))
        (same.symm ▸ RegionByte.nested (r := frameRegion start) (width := 8) fits hj)
        (CapacityByte.inRegion entry.capacityFits out)
    rw [write64_cells_outside _ _ _ _ (apart 112 (by decide)),
      write64_cells_outside _ _ _ _ (apart 104 (by decide))]
  have callerRegs := prepared.registers
  have spanRegs := stored.registers
  refine ⟨call, _, writes.append args, ⟨⟨prepared.pc, prepared.live.trans (stored.live.trans gate.running), frame,
    prepared.link, descriptor, table, cursor, src, size, dest, ?_, ?_, ?_, keep, subset, small, scratchFits, outputFits⟩,
    ?_, ?_, ?_, ?_, ?_, keepOut, saved, stackReadable⟩, ?_⟩
  · rw [descriptor, spanAt, frame]
    exact stackReadable 104 (by decide)
  · rw [descriptor, spanAt, frame, BitVec.add_assoc]
    exact stackReadable 112 (by decide)
  · rw [cursor, blockCursorSlot, frame]
    exact stackReadable 96 (by decide)
  · exact (callerRegs 19 (by decide) (by decide) (by decide) (by decide)).trans
      ((spanRegs 19 (by decide) (by decide)).trans gate.source)
  · exact (congrArg BitVec.toNat ((callerRegs 20 (by decide) (by decide) (by decide) (by decide)).trans
      (spanRegs 20 (by decide) (by decide)))).trans gate.countWord
  · exact (callerRegs 21 (by decide) (by decide) (by decide) (by decide)).trans
      ((spanRegs 21 (by decide) (by decide)).trans gate.scratch)
  · exact (callerRegs 22 (by decide) (by decide) (by decide) (by decide)).trans
      ((spanRegs 22 (by decide) (by decide)).trans gate.target)
  · rw [show call.readReg64 .x23 = span.readReg64 .x23 from callerRegs 23 (by decide) (by decide) (by decide) (by decide),
      stored.position, gate.position, chunkSize,
      BitVec.ofNat_add]
  · rw [spanTrace, argsTrace, gate.stack]

end Snappy.Compress.ARM64
