import SnappyProofs.FrameCompress.ARM64ChunkHeader
import SnappyProofs.FrameCompress.ARM64Copy

namespace Snappy.FrameCompress.ARM64

open Arm64

structure CopyPrepared (base : Addr) (raw : Bool) (before after : State) : Prop where
  pc : after.pc = pcAt base (copyTop raw true)
  src : after.readReg64 .x12 = if raw then before.readReg64 .x19 + before.readReg64 .x23 else before.readReg64 .x26
  count : after.readReg64 .x9 = if raw then before.readReg64 .x25 else before.readReg64 .x9
  dst : after.readReg64 .x24 = before.readReg64 .x24
  mem : after.mem = before.mem
  sp : after.sp = before.sp
  live : after.status = before.status
  registers : ∀ i : BitVec 5, i ≠ 9#5 → i ≠ 12#5 →
    after.readReg64 (.gpr i) = before.readReg64 (.gpr i)

theorem replay_copy_setup_observed {base : Addr} {s : State} (raw : Bool) (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + (if raw then 364#64 else 292#64)) :
    ∃ finish, LocalPath base (if raw then 2 else 1) (Schedule.copySetup base raw) s finish ∧ CopyPrepared base raw s finish := by
  cases raw
  · let finish := assign s .x12 (s.readReg64 .x26)
    have path := LocalPath.one ⟨73, by decide⟩ pc (by decide +kernel) image running (evalMove base s .x12 .x26)
    refine ⟨finish, ?_, ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩⟩
    · simpa [Schedule.copySetup, Schedule.control, Schedule.fetch, instructionAccess,
        Snappy.UncompressBlock.ARM64.instructionAccess, pc, finish] using path
    · change finish.pc = base + 296#64
      rw [assignPC, pc, BitVec.add_assoc]
      rfl
    · simp [finish, assign, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
    · exact assignOther s _ (by decide)
    · exact assignOther s _ (by decide)
    · intro i _ other
      exact assignOther s _ other
  · let a := assign s .x12 (s.readReg64 .x19 + s.readReg64 .x23)
    let finish := assign a .x9 (s.readReg64 .x25)
    have next : a.pc = base + 368#64 := by rw [assignPC, pc, BitVec.add_assoc]; rfl
    have one := LocalPath.one ⟨91, by decide⟩ pc (by decide +kernel) image running (evalAdd base s .x12 .x19 .x23)
    have two := LocalPath.one (after := finish) ⟨92, by decide⟩ next (by decide +kernel) image running
      (show (program base).evalInst (.logicalShift .W64 .ORR .x9 .xzr .x25 .LSL 0) a = finish by
        rw [evalMove, assignOther s _ (by decide)])
    refine ⟨finish, ?_, ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩⟩
    · simpa [Schedule.copySetup, Schedule.control, Schedule.fetch, instructionAccess,
        Snappy.UncompressBlock.ARM64.instructionAccess, pc, next] using one.append two
    · change finish.pc = base + 372#64
      rw [assignPC, next, BitVec.add_assoc]
      rfl
    · simp [finish, a, assign, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
    · simp [finish, assign, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
    · exact (assignOther a _ (by decide)).trans (assignOther s _ (by decide))

    · intro i first second
      exact (assignOther a _ first).trans (assignOther s _ second)

theorem replay_copy_setup {base : Addr} {s : State} (raw : Bool) (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + (if raw then 364#64 else 292#64)) :
    ∃ finish trace, LocalPath base (if raw then 2 else 1) trace s finish ∧ CopyPrepared base raw s finish := by
  obtain ⟨finish, path, fields⟩ := replay_copy_setup_observed raw image running pc
  exact ⟨finish, _, path, fields⟩

end Snappy.FrameCompress.ARM64
