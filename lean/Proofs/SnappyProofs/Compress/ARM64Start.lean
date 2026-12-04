import SnappyProofs.Compress.ARM64VarintLoop

namespace Snappy.Compress.ARM64

open Arm64
open EthLib.Networking.Encoding.Varint
open Snappy.GetUncompressedLength.ARM64 (StackWritable)

theorem replay_varint_setup {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 112#64) :
    ∃ next trace, WrapperSteps base 2 trace s next ∧ next.pc = base + 120#64 ∧
      next.readReg64 .x11 = s.readReg64 .x22 + 24#64 ∧ next.readReg64 .x12 = s.readReg64 .x20 ∧
      next.mem = s.mem ∧ next.sp = s.sp ∧ next.status = s.status ∧
      (∀ i : BitVec 5, i ≠ 11#5 → i ≠ 12#5 → next.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧ trace = fetches base [112, 116] := by
  let a := assign s .x11 (s.readReg64 .x22 + 24#64)
  let b := assign a .x12 (s.readReg64 .x20)
  have pcA : a.pc = base + 116#64 := by rw [assignPC, pc, BitVec.add_assoc]; rfl
  have first := WrapperSteps.oneAs (t := a) ⟨28, by decide⟩ pc (by decide +kernel) image running
    (eval_add_imm base s .x11 .x22 24)
  have second := WrapperSteps.oneAs (t := b) ⟨29, by decide⟩ pcA (by decide +kernel) image running
    (show (program base).evalInst (.logicalShift .W64 .ORR .x12 .xzr .x20 .LSL 0) a = b by
      rw [eval_move]
      have count : a.readReg64 .x20 = s.readReg64 .x20 := assignOther s _ (by decide)
      rw [count])
  refine ⟨b, _, first.append second, ?_, ?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · rw [assignPC, pcA, BitVec.add_assoc]; rfl
  · rw [show b.readReg64 .x11 = a.readReg64 .x11 from assignOther a _ (by decide)]
    simp [a, assign, State.writeReg64, State.readReg64, State.advancePC, RegFile.read, RegFile.write]
  · simp [b, assign, State.writeReg64, State.readReg64, State.advancePC, RegFile.read, RegFile.write]
  · intro i newStream count
    exact (assignOther a _ count).trans (assignOther s _ newStream)
  · simp [instructionAccess, fetchAt, fetches, pc, pcA]

theorem replay_start_loop {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 148#64)
    (aligned : s.spAligned = true) (stack : StackWritable s.mem s.sp)
    (separate : StackCodeSeparate base s.sp) :
    ∃ after trace, WrapperSteps base 2 trace s after ∧ after.pc = base + 156#64 ∧
      after.mem = s.mem.write64 (blockCursorSlot s) (s.readReg64 .x11) ∧
      after.readReg64 .x23 = 0#64 ∧ after.sp = s.sp ∧ after.status = s.status ∧
      (∀ i : BitVec 5, i ≠ 23#5 → after.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
      trace = [fetchAt base 148, writesAt (blockCursorSlot s) 8, fetchAt base 152] := by
  obtain ⟨next, _, cursor, nextPC, mem, sameSP, live, sameRegs, cursorTrace⟩ :=
    replay_cursor_slot image running pc aligned (stack 96 (by decide))
  let after := assign next .x23 0#64
  have imageNext : Loaded base next.mem := by
    rw [mem]
    exact loaded_after_write image separate 96 (by decide) _
  have zero := WrapperSteps.oneAs (t := after) ⟨38, by decide⟩ nextPC (by decide +kernel) imageNext (live.trans running)
    (eval_constant base next .x23 0 0)
  refine ⟨after, _, cursor.append zero, ?_, mem, ?_, sameSP, live, ?_, ?_⟩
  · rw [assignPC, nextPC, BitVec.add_assoc]; rfl
  · simp [after, assign, State.writeReg64, State.readReg64, State.advancePC, RegFile.read, RegFile.write]
  · intro i other
    exact (assignOther next _ other).trans (by simp [State.readReg64, sameRegs])
  · simp [cursorTrace, instructionAccess, fetchAt, nextPC]

end Snappy.Compress.ARM64
