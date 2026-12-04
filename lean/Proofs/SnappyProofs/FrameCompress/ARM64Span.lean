import SnappyProofs.FrameCompress.ARM64Stack
import SnappyProofs.FrameCompress.ARM64OutputGate

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.UncompressBlock.ARM64 (Access)
open Snappy.GetUncompressedLength.ARM64 (savePair store_pair)

def spanAt (s : State) : Addr := s.sp + 96#64
def checksumAt (s : State) : Addr := s.sp + 112#64

structure CrcPrepared (base : Addr) (before ready : State) : Prop where
  pc : ready.pc = crcBase base
  link : ready.readReg64 .lr = base + 196#64
  span : ready.readReg64 .x0 = spanAt before
  output : ready.readReg64 .x1 = checksumAt before
  pointer : ready.mem.read64 (spanAt before) = before.readReg64 .x19 + before.readReg64 .x23
  size : ready.mem.read64 (spanAt before + 8#64) = before.readReg64 .x25
  stack : ready.sp = before.sp
  live : ready.status = before.status
  wrapper : Loaded base ready.mem
  memory : ready.mem = (before.mem.write64 (spanAt before) (before.readReg64 .x19 + before.readReg64 .x23)).write64
    (spanAt before + 8#64) (before.readReg64 .x25)
  registers : ∀ i : BitVec 5, i ≠ 0#5 → i ≠ 1#5 → i ≠ 9#5 → i ≠ 30#5 →
    ready.readReg64 (.gpr i) = before.readReg64 (.gpr i)

theorem replay_crc_arguments_observed {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 176#64)
    (aligned : s.spAligned = true) (separate : CodeSeparate base s.sp)
    (lo : s.mem.canWrite (spanAt s) 8 = true)
    (hi : s.mem.canWrite (spanAt s + 8#64) 8 = true) :
    ∃ before, LocalPath base 5 (Schedule.checksumCall base s.sp) s before ∧ CrcPrepared base s before := by
  let address := s.readReg64 .x19 + s.readReg64 .x23
  let a := assign s .x9 address
  let stored := a.setMem (savePair .x9 .x25 (spanAt s) a)
  let b := stored.advancePC
  let c := assign b .x0 (spanAt s)
  let d := assign c .x1 (checksumAt s)
  let next := (d.writeReg64 .lr (base + 196#64)).setPC (crcBase base)
  have pcA : a.pc = base + 180#64 := by rw [assignPC, pc, BitVec.add_assoc]; rfl
  have pcB : b.pc = base + 184#64 := by
    simp [b, stored, State.setMem, State.advancePC, pcA, BitVec.add_assoc]
  have pcC : c.pc = base + 188#64 := by rw [assignPC, pcB, BitVec.add_assoc]; rfl
  have pcD : d.pc = base + 192#64 := by rw [assignPC, pcC, BitVec.add_assoc]; rfl
  have addrInst := LocalPath.one ⟨44, by decide⟩ pc (by decide +kernel) image running (evalAdd base s .x9 .x19 .x23)
  have spanInst := LocalPath.one ⟨45, by decide⟩ pcA (by decide +kernel) image running
    (store_pair (program base) a .x9 .x25 96#64 aligned lo hi)
  have kept : Loaded base b.mem := by
    exact loaded_stack_pair (s := a) image separate 96 (by decide) .x9 .x25
  have arg0 := LocalPath.one ⟨46, by decide⟩ pcB (by decide +kernel) kept running (evalAddImmediate base b .x0 .sp 96)
  have arg1 := LocalPath.one ⟨47, by decide⟩ pcC (by decide +kernel) kept running (evalAddImmediate base c .x1 .sp 112)
  have call := LocalPath.one ⟨48, by decide⟩ pcD (by decide +kernel) kept running
    (show (program base).evalInst (.bl (-1840)) d = next by
      simp [Program.evalInst, execInstWithSvc, next, pcD, crcBase, BitVec.add_assoc, BitVec.sub_eq_add_neg])
  have traced := addrInst.append (spanInst.append (arg0.append (arg1.append call)))
  have frame : a.readReg64 .sp = s.sp := rfl
  refine ⟨next, ?_, ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl, kept, ?_, ?_⟩⟩
  · simpa [Schedule.checksumCall, Schedule.savePair, Schedule.control, Schedule.fetch, Schedule.write,
      instructionAccess, Snappy.UncompressBlock.ARM64.instructionAccess, evalAddrMode, frame,
      show (RegWidth.W64 == RegWidth.W32) = false from rfl, pc, pcA, pcB, pcC, pcD] using traced
  · simp [next, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  · simp [next, d, c, assign, State.setPC, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  · simp [next, d, assign, State.setPC, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  · change (savePair .x9 .x25 (spanAt s) a).read64 (spanAt s) = address
    have value : a.readReg64 .x9 = address := by
      simp [a, assign, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
    unfold savePair
    rw [write64_read64_outside _ _ _ _]
    · rw [write64_read64_same, value]
    · intro i hi j hj
      intro equal
      have index := (BitVec.add_right_inj (spanAt s)).mp (by simpa [BitVec.add_assoc] using equal)
      have sizes := congrArg BitVec.toNat index
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at sizes
      omega
  · change (savePair .x9 .x25 (spanAt s) a).read64 (spanAt s + 8#64) = _
    change ((a.mem.write64 (spanAt s) (a.readReg64 .x9)).write64
      (spanAt s + 8#64) (a.readReg64 .x25)).read64 (spanAt s + 8#64) = _
    rw [write64_read64_same]
    exact assignOther _ _ (by decide)

  · change savePair .x9 .x25 (spanAt s) a = _
    have low : a.readReg64 .x9 = address := by
      simp [a, assign, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
    have high : a.readReg64 .x25 = s.readReg64 .x25 := assignOther _ _ (by decide)
    simp only [savePair, low, high]
    rfl
  · intro reg first second temp link
    simp [next, d, c, b, stored, a, assign, State.setPC, State.setMem, State.advancePC,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, first, second, temp, link]

theorem replay_crc_arguments {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 176#64)
    (aligned : s.spAligned = true) (separate : CodeSeparate base s.sp)
    (lo : s.mem.canWrite (spanAt s) 8 = true)
    (hi : s.mem.canWrite (spanAt s + 8#64) 8 = true) :
    ∃ before trace, LocalPath base 5 trace s before ∧ CrcPrepared base s before := by
  obtain ⟨before, path, facts⟩ := replay_crc_arguments_observed image running pc aligned separate lo hi
  exact ⟨before, _, path, facts⟩

end Snappy.FrameCompress.ARM64
