import SnappyProofs.Compress.ARM64Varint
import SnappyProofs.Compress.ARM64Schedule

namespace Snappy.Compress.ARM64

open Arm64

def spanAt (s : State) : Addr := s.sp + 104#64

structure BlockPrepared (base : Addr) (before ready : State) : Prop where
  pc : ready.pc = blockBase base
  link : ready.readReg64 .lr = base + 208#64
  span : ready.readReg64 .x0 = spanAt before
  table : ready.readReg64 .x1 = before.readReg64 .x21 + 8#64
  cursor : ready.readReg64 .x2 = blockCursorSlot before
  mem : ready.mem = before.mem
  stack : ready.sp = before.sp
  live : ready.status = before.status
  registers : ∀ i : BitVec 5, i ≠ 0#5 → i ≠ 1#5 → i ≠ 2#5 → i ≠ 30#5 →
    ready.readReg64 (.gpr i) = before.readReg64 (.gpr i)

theorem replay_block_arguments {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 192#64) :
    ∃ ready trace, WrapperSteps base 4 trace s ready ∧ BlockPrepared base s ready ∧ trace = fetches base [192, 196, 200, 204] := by
  let a := assign s .x0 (spanAt s)
  let b := assign a .x1 (s.readReg64 .x21 + 8#64)
  let c := assign b .x2 (blockCursorSlot s)
  let ready := (c.writeReg64 .lr (base + 208#64)).setPC (blockBase base)
  have pcA : a.pc = base + 196#64 := by rw [assignPC, pc, BitVec.add_assoc]; rfl
  have pcB : b.pc = base + 200#64 := by rw [assignPC, pcA, BitVec.add_assoc]; rfl
  have pcC : c.pc = base + 204#64 := by rw [assignPC, pcB, BitVec.add_assoc]; rfl
  have first := WrapperSteps.oneAs ⟨48, by decide⟩ pc (by decide +kernel) image running (eval_add_imm base s .x0 .sp 104)
  have second := WrapperSteps.oneAs ⟨49, by decide⟩ pcA (by decide +kernel) image running (eval_add_imm base a .x1 .x21 8)
  have third := WrapperSteps.oneAs ⟨50, by decide⟩ pcB (by decide +kernel) image running (eval_add_imm base b .x2 .sp 96)
  have call := WrapperSteps.oneAs ⟨51, by decide⟩ pcC (by decide +kernel) image running
    (show (program base).evalInst (.bl (-1116)) c = ready by
      simp [Program.evalInst, execInstWithSvc, ready, pcC, blockBase, BitVec.add_assoc, BitVec.sub_eq_add_neg])
  refine ⟨ready, _, ((first.append second).append third).append call, ⟨rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩, ?_⟩
  · simp [ready, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  · simp [ready, c, b, a, assign, State.setPC, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  · simp [ready, c, b, assign, State.setPC, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  · simp [ready, c, assign, State.setPC, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  · intro i descriptor table cursor link
    simp [ready, c, b, a, assign, State.setPC, State.advancePC, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write, descriptor, table, cursor, link]
  · simp [instructionAccess, fetches, fetchAt, pc, pcA, pcB, pcC]

end Snappy.Compress.ARM64
