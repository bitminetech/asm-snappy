import SnappyProofs.Compress.ARM64Capacity

namespace Snappy.Compress.ARM64

open Arm64

def shortBuffer (base : Addr) : Addr := base + 240#64

theorem replay_scratch_gate {base : Addr} {s : State} (loaded : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 56#64)
    (grant : s.mem.canRead (s.readReg64 .x21) 8 = true) :
    ∃ after trace, WrapperSteps base 4 trace s after ∧
      after.pc = (if (s.mem.read64 (s.readReg64 .x21)).toNat < 32776 then shortBuffer base else base + 72#64) ∧
      after.mem = s.mem ∧ after.sp = s.sp ∧ after.status = s.status ∧
      (∀ i : BitVec 5, i ≠ 9#5 → i ≠ 10#5 → after.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧ trace = scratchSchedule base (s.readReg64 .x21) := by
  let cap := s.mem.read64 (s.readReg64 .x21)
  let a := assign s .x9 cap
  let b := assign a .x10 32776#64
  let c := compare b cap 32776#64
  let after := c.setPC (base + if cap.toNat < 32776 then 240#64 else 72#64)
  have atA : a.pc = base + 60#64 := by rw [assignPC, pc, BitVec.add_assoc]; rfl
  have atB : b.pc = base + 64#64 := by rw [assignPC, atA, BitVec.add_assoc]; rfl
  have atC : c.pc = base + 68#64 := by simp [c, compare, State.advancePC, State.setPState, atB, BitVec.add_assoc]
  have first := WrapperSteps.oneAs (t := a) ⟨14, by decide⟩ pc (by decide +kernel) loaded running
    (show (program base).evalInst (.ldr .W64 .X64 false .x9 (.Offset .x21 0#64)) s = a by
      apply (eval_load base s .x9 .x21 0#64 (by intro impossible; cases impossible) (by simpa using grant)).trans
      simp [a, cap])
  have second := WrapperSteps.oneAs (t := b) ⟨15, by decide⟩ atA (by decide +kernel) loaded running
    (eval_constant base a .x10 32776 0)
  have third := WrapperSteps.oneAs (t := c) ⟨16, by decide⟩ atB (by decide +kernel) loaded running
    (show (program base).evalInst (.addSubShift .W64 .SUBS .xzr .x9 .x10 .LSL 0) b = c by
      rw [eval_cmp]
      simp [c, b, a, assign, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write])
  have last := WrapperSteps.oneAs (t := after) ⟨17, by decide⟩ atC (by decide +kernel) loaded running
    (eval_branch_below base b cap 32776 68 172 240 72 atC rfl rfl)
  refine ⟨after, _, ((first.append second).append third).append last, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · by_cases small : cap.toNat < 32776 <;> simp [after, cap, shortBuffer, State.setPC, small]
  · intro i capReg valueReg
    exact (assignOther a _ valueReg).trans (assignOther s _ capReg)
  · simp [instructionAccess, evalAddrMode, scratchSchedule, readsAt, fetchAt, pc, atA, atB, atC]


theorem replay_output_gate {base : Addr} {s : State} (loaded : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 100#64)
    (grant : s.mem.canRead (s.readReg64 .x22) 8 = true) :
    ∃ after trace, WrapperSteps base 3 trace s after ∧
      after.pc = (if (s.mem.read64 (s.readReg64 .x22)).toNat < (s.readReg64 .x9).toNat
        then shortBuffer base else base + 112#64) ∧
      after.mem = s.mem ∧ after.sp = s.sp ∧ after.status = s.status ∧
      (∀ i : BitVec 5, i ≠ 10#5 → after.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧ trace = outputSchedule base (s.readReg64 .x22) := by
  let cap := s.mem.read64 (s.readReg64 .x22)
  let required := s.readReg64 .x9
  let a := assign s .x10 cap
  let b := compare a cap required
  let after := b.setPC (base + if cap.toNat < required.toNat then 240#64 else 112#64)
  have atA : a.pc = base + 104#64 := by rw [assignPC, pc, BitVec.add_assoc]; rfl
  have atB : b.pc = base + 108#64 := by simp [b, compare, State.advancePC, State.setPState, atA, BitVec.add_assoc]
  have first := WrapperSteps.oneAs (t := a) ⟨25, by decide⟩ pc (by decide +kernel) loaded running
    (show (program base).evalInst (.ldr .W64 .X64 false .x10 (.Offset .x22 0#64)) s = a by
      apply (eval_load base s .x10 .x22 0#64 (by intro impossible; cases impossible) (by simpa using grant)).trans
      simp [a, cap])
  have middle := WrapperSteps.oneAs (t := b) ⟨26, by decide⟩ atA (by decide +kernel) loaded running
    (show (program base).evalInst (.addSubShift .W64 .SUBS .xzr .x10 .x9 .LSL 0) a = b by
      rw [eval_cmp]
      simp [b, a, assign, required, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write])
  have last := WrapperSteps.oneAs (t := after) ⟨27, by decide⟩ atB (by decide +kernel) loaded running
    (eval_branch_below base a cap required 108 132 240 112 atB rfl rfl)
  refine ⟨after, _, (first.append middle).append last, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · by_cases small : cap.toNat < required.toNat <;> simp [after, cap, required, shortBuffer, State.setPC, small]
  · intro i other
    exact assignOther s cap other
  · simp [instructionAccess, evalAddrMode, outputSchedule, readsAt, fetchAt, pc, atA, atB]


end Snappy.Compress.ARM64
