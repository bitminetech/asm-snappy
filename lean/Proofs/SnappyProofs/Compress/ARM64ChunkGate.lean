import SnappyProofs.Compress.ARM64Scalar
import SnappyProofs.Compress.ARM64Schedule

namespace Snappy.Compress.ARM64

open Arm64

private theorem slot {s : State} {r : BitVec 5} (other : r ≠ 31#5) (value : Addr) :
    (assign s (.gpr r) value).readReg64 (.gpr r) = value := by
  simp [assign, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, other]

private theorem comparePC (s : State) (r : Reg) (rhs : Addr) :
    (compare s (s.readReg64 r) rhs).pc = s.pc + 4#64 := by
  simp [compare, State.advancePC, State.setPState]

private theorem compareReg (s : State) (r read : Reg) (rhs : Addr) :
    (compare s (s.readReg64 r) rhs).readReg64 read = s.readReg64 read := by
  cases read <;> rfl

private theorem branchFull (base : Addr) (s : State) (pc : s.pc = base + 156#64) :
    let tested := compare s (s.readReg64 .x23) (s.readReg64 .x20)
    (program base).evalInst (.bCond .CS 52#64) tested = tested.setPC
      (if (s.readReg64 .x20).toNat ≤ (s.readReg64 .x23).toNat then base + 212#64 else base + 164#64) := by
  let tested := compare s (s.readReg64 .x23) (s.readReg64 .x20)
  have atBranch : tested.pc = base + 160#64 := by rw [comparePC, pc, BitVec.add_assoc]; rfl
  have carry : tested.pstate.c = decide ((s.readReg64 .x20).toNat ≤ (s.readReg64 .x23).toNat) :=
    carryGE _ _
  change (program base).evalInst (.bCond .CS 52#64) tested = tested.setPC
    (if (s.readReg64 .x20).toNat ≤ (s.readReg64 .x23).toNat then base + 212#64 else base + 164#64)
  by_cases complete : (s.readReg64 .x20).toNat ≤ (s.readReg64 .x23).toNat
  · simp [Program.evalInst, execInstWithSvc, ConditionHolds, State.setPC, atBranch, carry, complete, BitVec.add_assoc]
  · simp [Program.evalInst, execInstWithSvc, ConditionHolds, State.advancePC, State.setPC, atBranch,
      carry, complete, BitVec.add_assoc]

private theorem subtract (base : Addr) (s : State) :
    (program base).evalInst (.addSubShift .W64 .SUB .x9 .x20 .x23 .LSL 0) s =
      assign s .x9 (s.readReg64 .x20 - s.readReg64 .x23) := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg,
    State.writeReg, assign, eval_sub_result]

theorem replay_chunk_gate {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 156#64) :
    ∃ next trace,
      WrapperSteps base (if (s.readReg64 .x20).toNat ≤ (s.readReg64 .x23).toNat then 2 else 6) trace s next ∧
      next.pc = (if (s.readReg64 .x20).toNat ≤ (s.readReg64 .x23).toNat then base + 212#64 else base + 180#64) ∧
      (if (s.readReg64 .x20).toNat ≤ (s.readReg64 .x23).toNat then True
       else (next.readReg64 .x9).toNat =
        min ((s.readReg64 .x20).toNat - (s.readReg64 .x23).toNat) 65536) ∧
      next.mem = s.mem ∧ next.sp = s.sp ∧ next.status = s.status ∧
      (∀ i : BitVec 5, i ≠ 10#5 → i ≠ 9#5 → next.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
      trace = fetches base (if (s.readReg64 .x20).toNat ≤ (s.readReg64 .x23).toNat then [156, 160]
        else [156, 160, 164, 168, 172, 176]) := by
  let a := compare s (s.readReg64 .x23) (s.readReg64 .x20)
  let b := a.setPC (if (s.readReg64 .x20).toNat ≤ (s.readReg64 .x23).toNat then base + 212#64 else base + 164#64)
  have pcA : a.pc = base + 160#64 := by rw [comparePC, pc, BitVec.add_assoc]; rfl
  have first := WrapperSteps.oneAs ⟨39, by decide⟩ pc (by decide +kernel) image running (eval_cmp base s .x23 .x20)
  have second : WrapperSteps base 1 (instructionAccess a (.bCond .CS 52#64)) a b :=
    WrapperSteps.oneAs ⟨40, by decide⟩ pcA (by decide +kernel) image running (branchFull base s pc)
  by_cases complete : (s.readReg64 .x20).toNat ≤ (s.readReg64 .x23).toNat
  · simp only [complete, ite_true]
    exact ⟨b, _, first.append second, by simp [b, complete, State.setPC], trivial, rfl, rfl, rfl, fun _ _ _ => rfl, by simp [instructionAccess, fetches, fetchAt, pc, pcA]⟩
  · simp only [complete, ite_false]
    let remaining := b.readReg64 .x20 - b.readReg64 .x23
    let c := assign b .x9 remaining
    let d := assign c .x10 65536#64
    let e := compare d (d.readReg64 .x9) (d.readReg64 .x10)
    let next := assign e .x9 (if remaining.toNat < 65536 then remaining else 65536#64)
    have pcB : b.pc = base + 164#64 := by simp [b, complete, State.setPC]
    have pcC : c.pc = base + 168#64 := by rw [assignPC, pcB, BitVec.add_assoc]; rfl
    have pcD : d.pc = base + 172#64 := by rw [assignPC, pcC, BitVec.add_assoc]; rfl
    have pcE : e.pc = base + 176#64 := by rw [comparePC, pcD, BitVec.add_assoc]; rfl
    have value : d.readReg64 .x9 = remaining :=
      (assignOther c 65536#64 (by decide)).trans (slot (by decide) remaining)
    have limit : d.readReg64 .x10 = 65536#64 := slot (by decide) _
    have carry : e.pstate.c = decide (65536 ≤ remaining.toNat) := by
      change (AddWithCarry64 (d.readReg64 .x9) (~~~d.readReg64 .x10) true).2.c = _
      rw [carryGE, value, limit]
      rfl
    have select : (program base).evalInst (.condSelect .W64 .CSEL .x9 .x9 .x10 .CC) e = next := by
      simp only [Program.evalInst, execInstWithSvc, execCondSelect, ConditionHolds, State.readReg, State.writeReg]
      change assign e .x9 (if !e.pstate.c then e.readReg64 .x9 else e.readReg64 .x10) = next
      have readRemaining : e.readReg64 .x9 = remaining := (compareReg _ _ _ _).trans value
      have readLimit : e.readReg64 .x10 = 65536#64 := (compareReg _ _ _ _).trans limit
      rw [carry, readRemaining, readLimit]
      by_cases small : remaining.toNat < 65536
      · simp [next, small, Nat.not_le.mpr small]
      · simp [next, small, Nat.le_of_not_gt small]
    have third := WrapperSteps.oneAs ⟨41, by decide⟩ pcB (by decide +kernel) image running (subtract base b)
    have fourth := WrapperSteps.oneAs ⟨42, by decide⟩ pcC (by decide +kernel) image running
      (eval_constant base c .x10 1 16)
    have fifth := WrapperSteps.oneAs ⟨43, by decide⟩ pcD (by decide +kernel) image running (eval_cmp base d .x9 .x10)
    have sixth := WrapperSteps.oneAs ⟨44, by decide⟩ pcE (by decide +kernel) image running select
    refine ⟨next, _, ((((first.append second).append third).append fourth).append fifth).append sixth,
      ?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
    · rw [assignPC, pcE, BitVec.add_assoc]; rfl
    · change ((assign e (.gpr 25) _).readReg64 (.gpr 25)).toNat = _
      rw [slot (by decide)]
      have word : remaining.toNat = (s.readReg64 .x20).toNat - (s.readReg64 .x23).toNat := by
        change (s.readReg64 .x20 - s.readReg64 .x23).toNat = _
        apply BitVec.toNat_sub_of_le
        exact Nat.le_of_lt (Nat.lt_of_not_ge complete)
      by_cases small : remaining.toNat < 65536 <;> simp [small, ← word] <;> omega
    · intro r distinct10 distinct9
      rw [show next.readReg64 (.gpr r) = e.readReg64 (.gpr r) from assignOther e _ distinct9,
        compareReg, show d.readReg64 (.gpr r) = c.readReg64 (.gpr r) from assignOther c 65536#64 distinct10,
        show c.readReg64 (.gpr r) = b.readReg64 (.gpr r) from assignOther b _ distinct9]
      rfl
    · simp [instructionAccess, fetches, fetchAt, pc, pcA, pcB, pcC, pcD, pcE]

end Snappy.Compress.ARM64
