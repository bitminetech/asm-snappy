import SnappyProofs.FrameUncompress.X86_64Continue
import SnappyProofs.FrameUncompress.X86_64NonDataPublic

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)
open EthLib.Networking.Snappy (streamIdentifier)

def nonDataResult (p : Placement) (tag : UInt8) (used width : Nat) : Except Refusal Unit :=
  if tag.toNat = 255 ∧ inputPart p (used + 4) width ≠ streamIdentifier.drop 4
  then .error .identifier else .ok ()

structure NonDataReady (start : Invocation) (s : Cpu) (used width : Nat) (out : ByteArray) (tag : UInt8) : Prop where
  pc : s.rip = start.place.code + (if tag.toNat = 255 then 438#64 else 460#64)
  live : s.ms = none
  values : CursorValues start s used out.size
  memory : LoopMemory start s.mem out
  sizeReg : s.regs.rax.toNat = width
  sizeWord : s.mem.readSize .q (start.place.frameStart + 56#64) = BitVec.ofNat 64 width
  payload : s.regs.rsi = start.place.data + BitVec.ofNat 64 (used + 4)
  input : used + 4 + width ≤ start.place.bytes.size
  output : out.size ≤ start.place.length
  capacity : 24 + start.place.length ≤ start.place.capacity

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem replayNonData {start : Invocation} (entry : Entry start) {s : Cpu} {used width : Nat}
    {out : ByteArray} {tag : UInt8} (ready : NonDataReady start s used width out tag) :
    ∃ final trace, Path start.place.code trace s final ∧ NonDataSchedule start tag used width trace ∧
      trace.length ≤ 9 ∧
      match nonDataResult start.place tag used width with
      | .ok _ => LoopCursor start final (used + 4 + width) out
      | .error reason => FinishState start final ∧ FinishState.result start final (.error reason.reason) := by
  by_cases stream : tag.toNat = 255
  · have pc : s.rip = start.place.code + 438#64 := by rw [ready.pc, ite_eq_left stream]
    obtain ⟨seen, checked, mem, regs, live, endAt⟩ := replayIdentifier entry pc ready.live ready.memory.frame
    have values := ready.values.keep (SameCursor.regs regs)
    have intact : LoopMemory start seen.mem out := mem.symm ▸ ready.memory
    have shape := identifierValue entry ready.memory.frame ready.payload ready.sizeReg ready.input
    have rows := identifierEventsFromInput entry ready.memory.frame ready.sizeReg ready.payload ready.input
    have loops : validIdentifier s ↔ inputPart start.place (used + 4) width = streamIdentifier.drop 4 := by
      rw [shape]
      refine ⟨And.right, fun bytes => ⟨?_, bytes⟩⟩
      have length := inputPartLength ready.input
      rw [bytes] at length
      exact length.symm
    have count : (identifierEvents start.place s).length ≤ 6 := by
      unfold identifierEvents
      split
      · split <;> simp
      · simp
    by_cases exactId : inputPart start.place (used + 4) width = streamIdentifier.drop 4
    · have accept : seen.rip = start.place.code + 460#64 := by rw [endAt, ite_eq_left (loops.mpr exactId)]
      have sizeAt : seen.mem.readSize .q (start.place.frameStart + 56#64) = BitVec.ofNat 64 width := by
        rw [mem, ready.sizeWord]
      obtain ⟨final, moved, doneLoop⟩ := nextLoop entry accept live values intact sizeAt ready.input ready.output ready.capacity
      refine ⟨final, _, checked.append moved, ?_, ?_, ?_⟩
      · simp only [NonDataSchedule, stream, exactId, ite_true, rows]
      · simp only [List.length_append, advanceChunkEvents, List.length_cons, List.length_nil]
        omega
      · simpa [nonDataResult, exactId] using doneLoop
    · have reject : seen.rip = start.place.code + 512#64 := by
        rw [endAt, ite_eq_right (fun h => exactId (loops.mp h))]
      obtain ⟨final, refused, finish, status⟩ := finishRefusal entry .identifier reject live values.stack intact
      refine ⟨final, _, checked.append refused, ?_, ?_, ?_⟩
      · simp only [NonDataSchedule, stream, exactId, ite_true, ite_false, rows]
      · simp only [List.length_append]
        have n : (refusalEvents start.place.code .identifier).length = 2 := rfl
        omega
      · simpa [nonDataResult, stream, exactId] using And.intro finish status
  · have pc : s.rip = start.place.code + 460#64 := by rw [ready.pc, ite_eq_right stream]
    obtain ⟨final, moved, doneLoop⟩ := nextLoop entry pc ready.live ready.values ready.memory ready.sizeWord ready.input
      ready.output ready.capacity
    exact ⟨final, _, moved, by simp [NonDataSchedule, stream], by change 3 ≤ 9; decide,
      by simpa [nonDataResult, stream] using doneLoop⟩

end Snappy.FrameUncompress.X86_64
