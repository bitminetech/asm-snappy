import SnappyProofs.FrameUncompress.X86_64Finish
import SnappyProofs.FrameUncompress.X86_64AdvanceChunk
import SnappyProofs.FrameUncompress.X86_64IdentifierValue

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)

def endLoopEvents (p : Placement) : List (List Access) :=
  gateTrace p p.length ++ publishEvents p

set_option maxRecDepth 25000 in
theorem endLoop {start : Invocation} (entry : Entry start) {s : Cpu} {used : Nat} {bytes : ByteArray}
    (loop : LoopCursor start s used bytes) (complete : bytes.size = start.place.length) :
    ∃ final, Path start.place.code (endLoopEvents start.place) s final ∧
      FinishState start final ∧ FinishState.result start final (.ok (bytes, used)) := by
  obtain ⟨ready, phase, pc, live, mem, fixed⟩ := gateReplay entry loop.header
  have values := loop.values.keep (SameCursor.ofVolatile .rax rfl fixed)
  have entered : ready.rip = start.place.code + 474#64 := by rw [pc, gateTarget, ite_eq_left complete]
  have current : LoopMemory start ready.mem bytes := mem.symm ▸ loop.memory
  obtain ⟨final, published, finish, decoded⟩ := publishResult entry
    ⟨entered, live, current.frame, values.stack, current.consumedSlot, values.output, loop.capacity⟩
    values current complete
  rw [complete] at phase
  exact ⟨final, phase.append published, finish, decoded⟩

theorem finishRefusal {start : Invocation} (entry : Entry start) (r : Refusal) {s : Cpu} {bytes : ByteArray}
    (pc : s.rip = start.place.code + BitVec.ofNat 64 r.offset) (live : s.ms = none)
    (stack : s.regs.rsp = start.place.frameStart + 8#64) (memory : LoopMemory start s.mem bytes) :
    ∃ final, Path start.place.code (refusalEvents start.place.code r) s final ∧ FinishState start final ∧
      FinishState.result start final (.error r.reason) := by
  obtain ⟨after, path, atExit, status, nextStack, mem, _, nextLive⟩ := refuseAt entry r pc live memory.frame
  have intact : LoopMemory start after.mem bytes := mem.symm ▸ memory
  exact ⟨after, path, ⟨atExit, nextStack.trans stack, nextLive, intact.frame, intact.saved, intact.capacityWord⟩, status⟩

set_option maxRecDepth 25000 in
theorem nextLoop {start : Invocation} (entry : Entry start) {s : Cpu} {consumed width : Nat} {bytes : ByteArray}
    (pc : s.rip = start.place.code + 460#64) (live : s.ms = none)
    (values : CursorValues start s consumed bytes.size) (memory : LoopMemory start s.mem bytes)
    (chunkWidth : s.mem.readSize .q (start.place.frameStart + 56#64) = BitVec.ofNat 64 width)
    (inputBound : consumed + 4 + width ≤ start.place.bytes.size)
    (outputBound : bytes.size ≤ start.place.length)
    (capacity : 24 + start.place.length ≤ start.place.capacity) :
    ∃ final, Path start.place.code (advanceChunkEvents start.place) s final ∧
      LoopCursor start final (consumed + 4 + width) bytes := by
  obtain ⟨after, path, header, live', mem, regs⟩ := advanceChunkReplay entry pc live memory.frame values.stack
    values.usedWord chunkWidth
  have inRange : consumed + 4 + width < 2 ^ 64 := by
    have whole := s.regs.r12.isLt
    rw [values.size] at whole
    omega
  have updated : CursorValues start after (consumed + 4 + width) bytes.size := by
    constructor
    · rw [regs]; exact values.data
    · rw [regs]; exact values.size
    · rw [regs]; exact values.target
    · rw [regs]; exact values.output
    · rw [regs]
      change (BitVec.ofNat 64 (consumed + 4 + width)).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt inRange]
    · rw [regs]; exact values.produced
    · rw [regs]; exact values.stack
  exact ⟨after, path, ⟨header, live', updated, mem.symm ▸ memory, inputBound, outputBound, capacity⟩⟩

end Snappy.FrameUncompress.X86_64
