import SnappyProofs.FrameCompress.ARM64Checksum

namespace Snappy.FrameCompress.ARM64

open Arm64

def blockCursorSlot (s : State) : Addr := s.sp + 120#64

structure BlockPrepared (base : Addr) (before ready : State) : Prop where
  pc : ready.pc = blockBase base
  link : ready.readReg64 .lr = base + 252#64
  span : ready.readReg64 .x0 = spanAt before
  table : ready.readReg64 .x1 = before.readReg64 .x21 + 8#64
  cursor : ready.readReg64 .x2 = blockCursorSlot before
  mem : ready.mem = before.mem
  stack : ready.sp = before.sp
  live : ready.status = before.status
  registers : ∀ i : BitVec 5, i ≠ 0#5 → i ≠ 1#5 → i ≠ 2#5 → i ≠ 30#5 →
    ready.readReg64 (.gpr i) = before.readReg64 (.gpr i)

theorem replay_block_arguments_observed {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 236#64) :
    ∃ ready, LocalPath base 4 (Schedule.control base [236, 240, 244, 248]) s ready ∧ BlockPrepared base s ready := by
  let a := assign s .x0 (spanAt s)
  let b := assign a .x1 (s.readReg64 .x21 + 8#64)
  let c := assign b .x2 (blockCursorSlot s)
  let ready := (c.writeReg64 .lr (base + 252#64)).setPC (blockBase base)
  have pcA : a.pc = base + 240#64 := by rw [assignPC, pc, BitVec.add_assoc]; rfl
  have pcB : b.pc = base + 244#64 := by rw [assignPC, pcA, BitVec.add_assoc]; rfl
  have pcC : c.pc = base + 248#64 := by rw [assignPC, pcB, BitVec.add_assoc]; rfl
  have first := LocalPath.one ⟨59, by decide⟩ pc (by decide +kernel) image running (evalAddImmediate base s .x0 .sp 96)
  have second := LocalPath.one ⟨60, by decide⟩ pcA (by decide +kernel) image running (evalAddImmediate base a .x1 .x21 8)
  have third := LocalPath.one ⟨61, by decide⟩ pcB (by decide +kernel) image running (evalAddImmediate base b .x2 .sp 120)
  have call := LocalPath.one ⟨62, by decide⟩ pcC (by decide +kernel) image running
    (show (program base).evalInst (.bl (-1816)) c = ready by
      simp [Program.evalInst, execInstWithSvc, ready, pcC, blockBase, BitVec.add_assoc, BitVec.sub_eq_add_neg])
  refine ⟨ready, ?_, ⟨rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩⟩
  · simpa [Schedule.control, Schedule.fetch, instructionAccess, Snappy.UncompressBlock.ARM64.instructionAccess,
      pc, pcA, pcB, pcC] using ((first.append second).append third).append call
  · simp [ready, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  · simp [ready, c, b, a, assign, State.setPC, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  · simp [ready, c, b, assign, State.setPC, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  · simp [ready, c, assign, State.setPC, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  · intro i descriptor table cursor link
    simp [ready, c, b, a, assign, State.setPC, State.advancePC, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write, descriptor, table, cursor, link]

theorem replay_block_arguments {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 236#64) :
    ∃ ready trace, LocalPath base 4 trace s ready ∧ BlockPrepared base s ready := by
  obtain ⟨ready, path, facts⟩ := replay_block_arguments_observed image running pc
  exact ⟨ready, _, path, facts⟩

namespace Encoder

open Snappy.CompressBlock.ARM64 (CallEntry CallResult Invocation.returnsToLink)

def trace : List Snappy.CompressBlock.ARM64.Access → List Snappy.UncompressBlock.ARM64.Access
  | [] => []
  | .fetch pc :: rest => ⟨.fetch, pc, 4⟩ :: trace rest
  | .read a n :: rest => ⟨.read, a, n⟩ :: trace rest
  | .write a n :: rest => ⟨.write, a, n⟩ :: trace rest
  | .retire _ :: rest => trace rest

theorem invoke {base : Addr} {before ready : State}
    (prepared : BlockPrepared base before ready)
    (grants : CallEntry (blockBase base) ready) :
    ∃ finish bytes count accesses, Steps (program base) ready finish ∧
      CallResult (blockBase base) ready finish bytes count accesses ∧ finish.pc = base + 252#64 := by
  obtain ⟨finish, bytes, count, accesses, result⟩ := Snappy.CompressBlock.ARM64.compress_call grants
  exact ⟨finish, bytes, count, accesses, encoder_steps result, result,
    result.runs.returnsToLink.trans prepared.link⟩

end Encoder
end Snappy.FrameCompress.ARM64
