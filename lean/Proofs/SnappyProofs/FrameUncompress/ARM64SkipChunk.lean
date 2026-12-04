import SnappyProofs.FrameUncompress.ARM64ChunkView
import SnappyProofs.FrameUncompress.ARM64NextLoop

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 23000
set_option maxHeartbeats 7000000

theorem LoopReady.readOnly {origin : Invocation} {before after : State} {used : Nat} {bytes : ByteArray}
    (ready : LoopReady origin before used bytes)
    (memory : after.mem = before.mem) (stack : after.sp = before.sp) (status : after.status = before.status)
    (vectors : after.vregs = before.vregs) (registers : SameLoopRegisters after before) :
    LoopReady origin (after.setPC (origin.code + 88#64)) used bytes := by
  have image : Loaded origin.code after.mem := by rw [memory]; exact ready.frame.image
  have saved : Saved origin.cpu after.mem := by rw [memory]; exact ready.frame.saved
  have frame : after.sp = frameBase origin.cpu := stack.trans ready.frame.frame
  have aligned : after.spAligned = true := by
    unfold State.spAligned
    rw [stack]
    exact ready.frame.aligned
  have read : Snappy.GetUncompressedLength.ARM64.StackReadable after.mem after.sp := by
    rw [memory, stack]
    exact ready.frame.readable
  have layout : FrameReady origin (after.setPC (origin.code + 88#64)) :=
    ⟨image, status.trans ready.frame.running, saved, frame, aligned, read, vectors.trans ready.frame.vectors⟩
  have mem : MemoryFrame origin after.mem := by rw [memory]; exact ready.memory
  have input : after.readReg64 .x19 = origin.data := (registers 19 (by decide) (by decide)).trans ready.input
  have size : (after.readReg64 .x20).toNat = origin.bytes.size :=
    (congrArg (fun value : Addr => value.toNat) (registers 20 (by decide) (by decide))).trans ready.sourceSize
  have wanted : (after.readReg64 .x21).toNat = origin.length :=
    (congrArg (fun value : Addr => value.toNat) (registers 21 (by decide) (by decide))).trans ready.wanted
  have output : after.readReg64 .x22 = origin.output := (registers 22 (by decide) (by decide)).trans ready.output
  have report : after.readReg64 .x23 = origin.consumed := (registers 23 (by decide) (by decide)).trans ready.report
  have index : (after.readReg64 .x24).toNat = used :=
    (congrArg (fun value : Addr => value.toNat) (registers 24 (by decide) (by decide))).trans ready.index
  have outSize : (after.readReg64 .x25).toNat = bytes.size :=
    (congrArg (fun value : Addr => value.toNat) (registers 25 (by decide) (by decide))).trans ready.produced
  have first : after.readReg64 .x26 = if used = 0 then 1#64 else 0#64 :=
    (registers 26 (by decide) (by decide)).trans ready.first
  have data : after.readReg64 .x27 = origin.output + 24#64 :=
    (registers 27 (by decide) (by decide)).trans ready.outputData
  have content : Snappy.UncompressBlock.ARM64.ByteView after.mem (origin.output + 24#64) bytes := by
    rw [memory]
    exact ready.view
  have capacity : after.mem.read64 origin.output = origin.cpu.mem.read64 origin.output := by
    rw [memory]
    exact ready.capacity
  exact ⟨rfl, layout, mem, input, size, wanted, output, report, index, outSize, first, data,
    ready.inputRange, ready.outputRange, ready.enough, content, capacity⟩

theorem skipFramedChunk {origin : Invocation} {s : State} {used size : Nat} {out : ByteArray}
    (entry : Entry origin) (ready : LoopReady origin (s.setPC (origin.code + 88#64)) used out)
    (atBody : s.pc = origin.code + 160#64) (different : s.readReg32 .x10 ≠ 255#32)
    (skip : 1 < (s.readReg32 .x10).toNat) (length : (s.readReg64 .x28).toNat = size)
    (span : used + 4 + size ≤ origin.bytes.size) :
    ∃ final count trace, ActualPath origin count trace s final ∧ count ≤ 10 ∧
      LoopReady origin final (used + 4 + size) out ∧ (∀ earlier, Owned origin earlier trace) ∧
      trace = sequentialFetch origin.code [40, 41, 42, 43, 44, 45, 113, 114, 115, 116] := by
  obtain ⟨rows, sorted, actual, rowCount, next, _, _, shape, listed⟩ :=
    checkChunkType (s := s) ready.frame.image ready.frame.running atBody
  subst sorted
  let past := chunkDispatched origin.code s
  have nextPC : past.pc = origin.code + 452#64 := by
    simpa only [different, skip, ite_false, ite_true] using next
  have transfer := chunkDispatchView origin.code s
  have values : LoopReady origin (past.setPC (origin.code + 88#64)) used out :=
    ready.readOnly (after := past) transfer.memory transfer.stack transfer.running transfer.vectors transfer.register
  have sameSize : (past.readReg64 .x28).toNat = size := (congrArg (fun x : Addr => x.toNat) transfer.bodySize).trans length
  obtain ⟨tail, advances, loop, advanceOwned, advanceTrace⟩ := advanceLoop entry values nextPC sameSize span
  rw [ite_eq_right different] at listed
  have pure : ∀ site : Site, site.val ∈ [40, 41, 42, 43, 44, 45] → (decoded site).any noData = true := by decide +kernel
  obtain ⟨head, headOwned⟩ := stepsOnly entry actual listed pure
  refine ⟨_, _, _, head.append advances, by omega, loop, (fun earlier => (headOwned earlier).join (advanceOwned _)), ?_⟩
  rw [advanceTrace]
  rfl

end Snappy.FrameUncompress.ARM64
