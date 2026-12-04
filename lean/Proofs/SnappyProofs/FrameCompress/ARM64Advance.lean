import SnappyProofs.FrameCompress.ARM64ChunkGate

namespace Snappy.FrameCompress.ARM64

open Arm64

/-- The two representation branches meet after copying the chunk. -/
theorem replay_chunk_advance_observed {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 416#64) :
    ∃ finish, LocalPath base 2 (Schedule.control base [416, 420]) s finish ∧ finish.pc = base + 152#64 ∧
      finish.readReg64 .x23 = s.readReg64 .x23 + s.readReg64 .x25 ∧
      finish.mem = s.mem ∧ finish.sp = s.sp ∧ finish.status = s.status ∧
      (∀ i : BitVec 5, i ≠ 23#5 → finish.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  let a := assign s .x23 (s.readReg64 .x23 + s.readReg64 .x25)
  let finish := a.setPC (base + 152#64)
  have branchPC : a.pc = base + 420#64 := by rw [assignPC, pc, BitVec.add_assoc]; rfl
  have first := LocalPath.one ⟨104, by decide⟩ pc (by decide +kernel) image running (evalAdd base s .x23 .x23 .x25)
  have branch := LocalPath.one ⟨105, by decide⟩ branchPC (by decide +kernel) image running
    (show (program base).evalInst (.b (-268)) a = finish by
      simp [Program.evalInst, execInstWithSvc, finish, branchPC, BitVec.add_assoc])
  refine ⟨finish, ?_, rfl, ?_, rfl, rfl, rfl, ?_⟩
  · simpa [Schedule.control, Schedule.fetch, instructionAccess, Snappy.UncompressBlock.ARM64.instructionAccess,
      pc, branchPC, finish] using first.append branch
  · simp [finish, a, assign, State.setPC, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  · intro i other
    exact assignOther s _ other

theorem replay_chunk_advance {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 416#64) :
    ∃ finish trace, LocalPath base 2 trace s finish ∧ finish.pc = base + 152#64 ∧
      finish.readReg64 .x23 = s.readReg64 .x23 + s.readReg64 .x25 ∧
      finish.mem = s.mem ∧ finish.sp = s.sp ∧ finish.status = s.status ∧
      (∀ i : BitVec 5, i ≠ 23#5 → finish.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  obtain ⟨finish, path, pcEnd, position, mem, sp, live, preserved⟩ := replay_chunk_advance_observed image running pc
  exact ⟨finish, _, path, pcEnd, position, mem, sp, live, preserved⟩

end Snappy.FrameCompress.ARM64
