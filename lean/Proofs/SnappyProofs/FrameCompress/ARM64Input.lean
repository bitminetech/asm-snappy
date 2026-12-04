import SnappyProofs.FrameCompress.ARM64Scalar
import SnappyProofs.FrameCompress.ARM64Schedule

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access)

structure SourceReady (s before after : State) : Prop where
  source : after.readReg64 .x19 = s.readReg64 .x0 + before.mem.read64 (s.readReg64 .x0 + 8#64)
  length : after.readReg64 .x20 = before.mem.read64 (s.readReg64 .x0 + 16#64)
  scratch : after.readReg64 .x21 = s.readReg64 .x1
  target : after.readReg64 .x22 = s.readReg64 .x2
  memory : after.mem = before.mem
  live : after.status = before.status
  sp : after.sp = before.sp

theorem replay_input_observed {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 28#64)
    (offset : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true)
    (count : s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true) :
    ∃ next trace, LocalPath base 5 trace s next ∧ SourceReady s s next ∧ next.pc = base + 48#64 ∧
      trace = Schedule.input base (s.readReg64 .x0) := by
  let a := assign s .x9 (s.mem.read64 (s.readReg64 .x0 + 8#64))
  let b := assign a .x19 (a.readReg64 .x0 + a.readReg64 .x9)
  let c := assign b .x20 (b.mem.read64 (b.readReg64 .x0 + 16#64))
  let d := assign c .x21 (c.readReg64 .x1)
  let e := assign d .x22 (d.readReg64 .x2)
  have pcA : a.pc = base + 32#64 := by rw [assignPC, pc, BitVec.add_assoc]; rfl
  have pcB : b.pc = base + 36#64 := by rw [assignPC, pcA, BitVec.add_assoc]; rfl
  have pcC : c.pc = base + 40#64 := by rw [assignPC, pcB, BitVec.add_assoc]; rfl
  have pcD : d.pc = base + 44#64 := by rw [assignPC, pcC, BitVec.add_assoc]; rfl
  have pcE : e.pc = base + 48#64 := by rw [assignPC, pcD, BitVec.add_assoc]; rfl
  have offsetRead := evalRead64 base s .x9 0 8 offset
  have sourceP := evalAdd base a .x19 .x0 .x9
  have bSource : b.readReg64 .x0 = s.readReg64 .x0 := by
    simp [b, a, assign, State.writeReg64, State.readReg64, State.advancePC, RegFile.read, RegFile.write]
  have countRead : b.mem.canRead (b.readReg64 .x0 + 16#64) 8 = true := by
    change s.mem.canRead (b.readReg64 .x0 + 16#64) 8 = true
    rwa [bSource]
  have first := LocalPath.one ⟨7, by decide⟩ pc (by decide +kernel) image running offsetRead
  have second := LocalPath.one ⟨8, by decide⟩ pcA (by decide +kernel) image running sourceP
  have third := LocalPath.one ⟨9, by decide⟩ pcB (by decide +kernel) image running
    (evalRead64 base b .x20 0 16 countRead)
  have fourth := LocalPath.one ⟨10, by decide⟩ pcC (by decide +kernel) image running (evalMove base c .x21 .x1)
  have fifth := LocalPath.one ⟨11, by decide⟩ pcD (by decide +kernel) image running (evalMove base d .x22 .x2)
  refine ⟨e, _, first.append (second.append (third.append (fourth.append fifth))), ?_, pcE, ?_⟩
  · constructor <;> simp [a, b, c, d, e, assign, State.writeReg64, State.readReg64, State.advancePC,
      RegFile.read, RegFile.write]
  · simp [Schedule.input, Schedule.fetch, Schedule.read, instructionAccess,
      Snappy.UncompressBlock.ARM64.instructionAccess, evalAddrMode, pc, pcA, pcB, pcC, pcD, bSource]

theorem replay_input {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 28#64)
    (offset : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true)
    (count : s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true) :
    ∃ next trace, LocalPath base 5 trace s next ∧ SourceReady s s next ∧ next.pc = base + 48#64 := by
  obtain ⟨next, trace, path, facts, finish, _⟩ := replay_input_observed image running pc offset count
  exact ⟨next, trace, path, facts, finish⟩

end Snappy.FrameCompress.ARM64
