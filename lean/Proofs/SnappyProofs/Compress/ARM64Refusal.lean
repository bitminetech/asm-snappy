import SnappyProofs.Compress.ARM64BufferGates
import SnappyProofs.Compress.ARM64Epilogue

namespace Snappy.Compress.ARM64

open Arm64

theorem replay_buffer_refusal {base : Addr} {s : State} (loaded : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = shortBuffer base) :
    ∃ after trace, WrapperSteps base 2 trace s after ∧ after.pc = restoreEntry base ∧
      after.readReg64 .x0 = 1#64 ∧ after.mem = s.mem ∧ after.sp = s.sp ∧ after.status = s.status ∧ trace = fetches base [240, 244] := by
  let a := assign s .x0 1#64
  let after := a.setPC (restoreEntry base)
  have atA : a.pc = base + 244#64 := by rw [assignPC, pc, shortBuffer, BitVec.add_assoc]; rfl
  have start := WrapperSteps.oneAs (t := a) ⟨60, by decide⟩ pc (by decide +kernel) loaded running
    (eval_constant base s .x0 1 0)
  have jump := WrapperSteps.oneAs (t := after) ⟨61, by decide⟩ atA (by decide +kernel) loaded running
    (show (program base).evalInst (.b 8#64) a = after by
      simp [Program.evalInst, execInstWithSvc, after, atA, restoreEntry, BitVec.add_assoc])
  refine ⟨after, _, start.append jump, rfl, ?_, rfl, rfl, rfl, ?_⟩
  · simp [after, a, assign, State.setPC, State.writeReg64, State.readReg64, State.advancePC, RegFile.read, RegFile.write]
  · simp [instructionAccess, fetches, fetchAt, atA, pc, shortBuffer]

theorem replay_large_refusal {base : Addr} {s : State} (loaded : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 248#64) :
    ∃ after trace, WrapperSteps base 1 trace s after ∧ after.pc = restoreEntry base ∧
      after.readReg64 .x0 = 3#64 ∧ after.mem = s.mem ∧ after.sp = s.sp ∧ after.status = s.status ∧ trace = fetches base [248] := by
  let after := assign s .x0 3#64
  have start := WrapperSteps.oneAs (t := after) ⟨62, by decide⟩ pc (by decide +kernel) loaded running
    (eval_constant base s .x0 3 0)
  refine ⟨after, _, start, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · rw [restoreEntry, assignPC, pc, BitVec.add_assoc]; rfl
  · simp [after, assign, State.writeReg64, State.readReg64, State.advancePC, RegFile.read, RegFile.write]
  · simp [instructionAccess, fetches, fetchAt, pc]

end Snappy.Compress.ARM64
