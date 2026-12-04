import SnappyProofs.FrameUncompress.X86_64Continue
import SnappyProofs.FrameUncompress.X86_64Envelope

namespace Snappy.FrameUncompress.X86_64

open X86

structure LoopHeadResult (start : Invocation) (s : Cpu) (used : Nat) (output : ByteArray) : Prop where
  live : s.ms = none
  cursor : CursorValues start s used output.size
  memory : LoopMemory start s.mem output
  route : if start.place.bytes.size < used + 4 then s.rip = start.place.code + 540#64
    else HeaderAt start s used

set_option maxRecDepth 25000 in
theorem replayLoopHead {start : Invocation} (entry : Entry start) {s : Cpu} {used : Nat} {out : ByteArray}
    (loop : LoopCursor start s used out) (missing : out.size < start.place.length) :
    ∃ final, Path start.place.code (gateTrace start.place out.size) s final ∧
      LoopHeadResult start final used out := by
  obtain ⟨checked, trace, pc, live, same, fixed⟩ := gateReplay entry loop.header
  have liveRegs := loop.values.keep (SameCursor.ofVolatile .rax rfl fixed)
  have unchanged : LoopMemory start checked.mem out := same.symm ▸ loop.memory
  rw [gateTarget, ite_eq_right (Nat.ne_of_lt missing)] at pc
  refine ⟨checked, trace, ⟨live, liveRegs, unchanged, ?_⟩⟩
  by_cases short : start.place.bytes.size < used + 4
  · rw [ite_eq_left short]
    rwa [ite_eq_left short] at pc
  · rw [ite_eq_right short]
    rw [ite_eq_right short] at pc
    exact ⟨pc, live, unchanged.frame, liveRegs.data, liveRegs.usedWord, liveRegs.stack, by omega⟩

theorem shortHeaderList {bytes : List UInt8} (short : bytes.length < 4) (need : Nat) (first : Bool) :
    nextChunk need first bytes = .error .truncated := by
  rcases bytes with _ | ⟨tag, _ | ⟨lo, _ | ⟨mid, _ | ⟨hi, rest⟩⟩⟩⟩
  all_goals first | rfl | simp only [List.length_cons] at short; omega

theorem fullHeaderList {bytes : List UInt8} (enough : 4 ≤ bytes.length) :
    ∃ tag low middle high rest, bytes = tag :: low :: middle :: high :: rest := by
  rcases bytes with _ | ⟨tag, _ | ⟨lo, _ | ⟨mid, _ | ⟨hi, rest⟩⟩⟩⟩
  all_goals first | exact ⟨tag, lo, mid, hi, rest, rfl⟩ | simp only [List.length_cons, List.length_nil] at enough; omega

end Snappy.FrameUncompress.X86_64
