import SnappyProofs.FrameUncompress.ARM64ChunkType
import SnappyProofs.FrameUncompress.ARM64IdentifierBody
import SnappyProofs.FrameUncompress.ARM64LoopHeader

namespace Snappy.FrameUncompress.ARM64

open Arm64

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

structure LoopView (before after : State) : Prop where
  memory : after.mem = before.mem
  stack : after.sp = before.sp
  running : after.status = before.status
  vectors : after.vregs = before.vregs
  register : SameLoopRegisters after before
  bodySize : after.readReg64 .x28 = before.readReg64 .x28

theorem chunkDispatchView (base : Addr) (s : State) : LoopView s (chunkDispatched base s) := by
  have keep (i : BitVec 5) (different : i ≠ 12#5) :
      (chunkDispatched base s).regs.regs i = s.regs.regs i := by
    unfold chunkDispatched
    split <;> simp [identifierDispatch, dataDispatch, bodyPointer, compareWord, State.setPC, State.setPState,
      State.advancePC, State.writeReg64, RegFile.write, different]
  unfold chunkDispatched
  split
  all_goals
    refine ⟨rfl, rfl, rfl, rfl, ?_, rfl⟩
    intro i low high
    have different : i ≠ 12#5 := by intro equal; subst i; contradiction
    have h := keep i different
    simpa only [chunkDispatched, loopRegisters, ite_true, ite_false, *] using h

theorem identifierCheckedView (base : Addr) (s : State) : LoopView s (identifierChecked base s) := by
  have preserve (i : BitVec 5) (r9 : i ≠ 9#5) (r10 : i ≠ 10#5) (r11 : i ≠ 11#5) :
      (identifierChecked base s).regs.regs i = s.regs.regs i := by
    unfold identifierChecked
    split
    · split <;> simp [identifierLengthTest, highCheck, lowCheck, lowLoaded, highLoaded, magicLowHalf,
        magicWholeWord, magicHigh, subtractFlags, compareWord, State.setPC, State.setPState,
        State.advancePC, State.writeReg64, RegFile.write, r9, r10, r11]
    · rfl
  unfold identifierChecked
  by_cases size : s.readReg64 .x28 = 6#64
  · rw [ite_eq_left size]
    by_cases word : identifierLow s = 0x50614e73#32
    · rw [ite_eq_left word]
      refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
      · intro i low high
        have h := preserve i (by intro eq; subst i; contradiction) (by intro eq; subst i; contradiction)
          (by intro eq; subst i; contradiction)
        simpa only [identifierChecked, size, word, ite_true, loopRegisters] using h
      · have h : (identifierChecked base s).readReg64 .x28 = s.readReg64 .x28 :=
          preserve 28 (by decide) (by decide) (by decide)
        simpa only [identifierChecked, size, word, ite_true] using h
    · rw [ite_eq_right word]
      refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
      · intro i low high
        have h := preserve i (by intro eq; subst i; contradiction) (by intro eq; subst i; contradiction)
          (by intro eq; subst i; contradiction)
        simpa only [identifierChecked, size, word, ite_true, ite_false, loopRegisters] using h
      · have h : (identifierChecked base s).readReg64 .x28 = s.readReg64 .x28 :=
          preserve 28 (by decide) (by decide) (by decide)
        simpa only [identifierChecked, size, word, ite_true, ite_false] using h
  · rw [ite_eq_right size]
    exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, rfl⟩

end Snappy.FrameUncompress.ARM64
