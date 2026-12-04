import SnappyProofs.Compress.ARM64BlockArguments

namespace Snappy.Compress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.GetUncompressedLength.ARM64 (SaveSite savePair StackWritable store_pair)

def chunkSource (s : State) : Addr := s.readReg64 .x19 + s.readReg64 .x23
def chunkLength (s : State) : Addr := s.readReg64 .x9

structure SpanPrepared (base : Addr) (before after : State) : Prop where
  pc : after.pc = base + 192#64
  mem : after.mem = (before.mem.write64 (spanAt before) (chunkSource before)).write64
    (spanAt before + 8#64) (chunkLength before)
  image : Loaded base after.mem
  position : after.readReg64 .x23 = before.readReg64 .x23 + chunkLength before
  stack : after.sp = before.sp
  live : after.status = before.status
  registers : ∀ i : BitVec 5, i ≠ 10#5 → i ≠ 23#5 → after.readReg64 (.gpr i) = before.readReg64 (.gpr i)

set_option maxHeartbeats 3500000 in
theorem replay_chunk_span {base : Addr} {s : State} (loaded : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 180#64) (aligned : s.spAligned = true)
    (stack : StackWritable s.mem s.sp) (separate : StackCodeSeparate base s.sp) :
    ∃ after trace, WrapperSteps base 3 trace s after ∧ SpanPrepared base s after ∧
      trace = [fetchAt base 180, fetchAt base 184, writesAt (s.sp + 104#64) 8,
        writesAt (s.sp + 112#64) 8, fetchAt base 188] := by
  let a := assign s .x10 (chunkSource s)
  let slot : SaveSite := ⟨.x10, .x9, 104⟩
  let b := slot.save a
  let after := assign b .x23 (s.readReg64 .x23 + chunkLength s)
  have atA : a.pc = base + 184#64 := by rw [assignPC, pc, BitVec.add_assoc]; rfl
  have atB : b.pc = base + 188#64 := by simp [b, slot, SaveSite.save, State.setMem, State.advancePC, atA, BitVec.add_assoc]
  have first := WrapperSteps.oneAs (t := a) ⟨45, by decide⟩ pc (by decide +kernel) loaded running
    (show (program base).evalInst (.addSubShift .W64 .ADD .x10 .x19 .x23 .LSL 0) s = a by
      simp [eval_add, a, chunkSource, shift64])
  have write10 : a.mem.canWrite (a.sp + 104#64) 8 = true := stack 104 (by decide)
  have write9 : a.mem.canWrite (a.sp + 104#64 + 8#64) 8 = true := by
    rw [BitVec.add_assoc]
    exact stack 112 (by decide)
  have second := WrapperSteps.oneAs (t := b) ⟨46, by decide⟩ atA (by decide +kernel) loaded running
    (store_pair (program base) a .x10 .x9 104 aligned write10 write9)
  have loadedB : Loaded base b.mem := loaded_after_pair (s := a) loaded separate 104 (by decide) .x10 .x9
  have third := WrapperSteps.oneAs (t := after) ⟨47, by decide⟩ atB (by decide +kernel) loadedB running
    (show (program base).evalInst (.addSubShift .W64 .ADD .x23 .x23 .x9 .LSL 0) b = after by
      rw [eval_add]
      have pos : b.readReg64 .x23 = s.readReg64 .x23 := assignOther s (chunkSource s) (by decide : (23 : BitVec 5) ≠ 10)
      have len : b.readReg64 .x9 = chunkLength s := assignOther s (chunkSource s) (by decide : (9 : BitVec 5) ≠ 10)
      simp [pos, len, after, shift64])
  refine ⟨after, _, (first.append second).append third,
    ⟨?_, ?_, loadedB, ?_, rfl, rfl, ?_⟩, ?_⟩
  · rw [assignPC, atB, BitVec.add_assoc]; rfl
  · simp [after, b, slot, SaveSite.save, savePair, a, chunkSource, chunkLength, spanAt, assign,
      State.setMem, State.writeReg64, State.advancePC, State.readReg64, RegFile.read, RegFile.write]
  · simp [after, assign, State.writeReg64, State.advancePC, State.readReg64, RegFile.read, RegFile.write]
  · intro i addressReg positionReg
    exact (assignOther b _ positionReg).trans (assignOther s _ addressReg)
  · have stackPointer : a.sp = s.sp := rfl
    simp [instructionAccess, evalAddrMode, fetchAt, writesAt, pc, atA, atB, stackPointer, State.readReg64,
      show (RegWidth.W64 == RegWidth.W32) = false by decide +kernel,
      BitVec.add_assoc]

theorem replay_backedge {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 208#64) :
    WrapperSteps base 1 (instructionAccess s (.b (-52))) s (s.setPC (base + 156#64)) := by
  apply WrapperSteps.oneAs ⟨52, by decide⟩ pc (by decide +kernel) image running
  simp [Program.evalInst, execInstWithSvc, pc, BitVec.add_assoc]

end Snappy.Compress.ARM64
