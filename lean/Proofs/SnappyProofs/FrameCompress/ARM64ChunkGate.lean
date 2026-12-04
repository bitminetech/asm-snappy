import SnappyProofs.FrameCompress.ARM64Schedule
import SnappyProofs.FrameCompress.ARM64ScratchGate

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (subtract_word subtract_carry)

private theorem slot {s : State} {r : BitVec 5} (other : r ≠ 31#5) (value : Addr) :
    (assign s (.gpr r) value).readReg64 (.gpr r) = value := by
  simp [assign, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, other]

private theorem comparePC (s : State) (r : Reg) (rhs : Addr) :
    (compare s .xzr r rhs).pc = s.pc + 4#64 := by
  simp [compare, State.advancePC, State.setPState, State.writeReg64]

private theorem compareReg (s : State) (r read : Reg) (rhs : Addr) :
    (compare s .xzr r rhs).readReg64 read = s.readReg64 read := by
  cases read <;> rfl

private theorem branchFull (base : Addr) (s : State) (pc : s.pc = base + 152#64) :
    let tested := compare s .xzr .x23 (s.readReg64 .x20)
    (program base).evalInst (.bCond .CS 268#64) tested = tested.setPC
      (if (s.readReg64 .x20).toNat ≤ (s.readReg64 .x23).toNat then base + 424#64 else base + 160#64) := by
  let tested := compare s .xzr .x23 (s.readReg64 .x20)
  have atBranch : tested.pc = base + 156#64 := by rw [comparePC, pc, BitVec.add_assoc]; rfl
  have carry : tested.pstate.c = decide ((s.readReg64 .x20).toNat ≤ (s.readReg64 .x23).toNat) :=
    subtract_carry _ _
  change (program base).evalInst (.bCond .CS 268#64) tested = tested.setPC
    (if (s.readReg64 .x20).toNat ≤ (s.readReg64 .x23).toNat then base + 424#64 else base + 160#64)
  by_cases complete : (s.readReg64 .x20).toNat ≤ (s.readReg64 .x23).toNat
  · simp [Program.evalInst, execInstWithSvc, ConditionHolds, State.setPC, atBranch, carry, complete, BitVec.add_assoc]
  · simp [Program.evalInst, execInstWithSvc, ConditionHolds, State.advancePC, State.setPC, atBranch,
      carry, complete, BitVec.add_assoc]

private theorem subtract (base : Addr) (s : State) :
    (program base).evalInst (.addSubShift .W64 .SUB .x25 .x20 .x23 .LSL 0) s =
      assign s .x25 (s.readReg64 .x20 - s.readReg64 .x23) := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg,
    State.writeReg, assign, subtract_word]

theorem replay_chunk_gate_observed {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 152#64) :
    ∃ next,
      LocalPath base (if (s.readReg64 .x20).toNat ≤ (s.readReg64 .x23).toNat then 2 else 6)
        (Schedule.chunkGate base (decide ((s.readReg64 .x20).toNat ≤ (s.readReg64 .x23).toNat))) s next ∧
      next.pc = (if (s.readReg64 .x20).toNat ≤ (s.readReg64 .x23).toNat then base + 424#64 else base + 176#64) ∧
      (if (s.readReg64 .x20).toNat ≤ (s.readReg64 .x23).toNat then True
       else (next.readReg64 .x25).toNat =
        min ((s.readReg64 .x20).toNat - (s.readReg64 .x23).toNat) 65536) ∧
      next.mem = s.mem ∧ next.sp = s.sp ∧ next.status = s.status ∧
      (∀ i : BitVec 5, i ≠ 9#5 → i ≠ 25#5 → next.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  let a := compare s .xzr .x23 (s.readReg64 .x20)
  let b := a.setPC (if (s.readReg64 .x20).toNat ≤ (s.readReg64 .x23).toNat then base + 424#64 else base + 160#64)
  have pcA : a.pc = base + 156#64 := by rw [comparePC, pc, BitVec.add_assoc]; rfl
  have first := LocalPath.one ⟨38, by decide⟩ pc (by decide +kernel) image running (evalCompare base s .x23 .x20)
  have second : LocalPath base 1 (instructionAccess a (.bCond .CS 268#64)) a b :=
    LocalPath.one ⟨39, by decide⟩ pcA (by decide +kernel) image running (branchFull base s pc)
  by_cases complete : (s.readReg64 .x20).toNat ≤ (s.readReg64 .x23).toNat
  · simp only [complete, ite_true, decide_true]
    refine ⟨b, ?_, by simp [b, complete, State.setPC], trivial, rfl, rfl, rfl, fun _ _ _ => rfl⟩
    simpa [Schedule.chunkGate, Schedule.control, Schedule.fetch, instructionAccess,
      Snappy.UncompressBlock.ARM64.instructionAccess, pc, pcA] using first.append second
  · simp only [complete, ite_false, decide_false]
    let remaining := b.readReg64 .x20 - b.readReg64 .x23
    let c := assign b .x25 remaining
    let d := assign c .x9 65536#64
    let e := compare d .xzr .x25 (d.readReg64 .x9)
    let next := assign e .x25 (if remaining.toNat < 65536 then remaining else 65536#64)
    have pcB : b.pc = base + 160#64 := by simp [b, complete, State.setPC]
    have pcC : c.pc = base + 164#64 := by rw [assignPC, pcB, BitVec.add_assoc]; rfl
    have pcD : d.pc = base + 168#64 := by rw [assignPC, pcC, BitVec.add_assoc]; rfl
    have pcE : e.pc = base + 172#64 := by rw [comparePC, pcD, BitVec.add_assoc]; rfl
    have value : d.readReg64 .x25 = remaining :=
      (assignOther c 65536#64 (by decide)).trans (slot (by decide) remaining)
    have limit : d.readReg64 .x9 = 65536#64 := slot (by decide) _
    have carry : e.pstate.c = decide (65536 ≤ remaining.toNat) := by
      change (AddWithCarry64 (d.readReg64 .x25) (~~~d.readReg64 .x9) true).2.c = _
      rw [subtract_carry, value, limit]
      rfl
    have select : (program base).evalInst (.condSelect .W64 .CSEL .x25 .x25 .x9 .CC) e = next := by
      simp only [Program.evalInst, execInstWithSvc, execCondSelect, ConditionHolds, State.readReg, State.writeReg]
      change assign e .x25 (if !e.pstate.c then e.readReg64 .x25 else e.readReg64 .x9) = next
      have readRemaining : e.readReg64 .x25 = remaining := (compareReg _ _ _ _).trans value
      have readLimit : e.readReg64 .x9 = 65536#64 := (compareReg _ _ _ _).trans limit
      rw [carry, readRemaining, readLimit]
      by_cases small : remaining.toNat < 65536
      · simp [next, small, Nat.not_le.mpr small]
      · simp [next, small, Nat.le_of_not_gt small]
    have third := LocalPath.one ⟨40, by decide⟩ pcB (by decide +kernel) image running (subtract base b)
    have fourth := LocalPath.one ⟨41, by decide⟩ pcC (by decide +kernel) image running
      (evalMoveZero base c .x9 1 16)
    have fifth := LocalPath.one ⟨42, by decide⟩ pcD (by decide +kernel) image running (evalCompare base d .x25 .x9)
    have sixth := LocalPath.one ⟨43, by decide⟩ pcE (by decide +kernel) image running select
    refine ⟨next, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
    · simpa [Schedule.chunkGate, Schedule.control, Schedule.fetch, instructionAccess,
        Snappy.UncompressBlock.ARM64.instructionAccess, pc, pcA, pcB, pcC, pcD, pcE] using
        ((((first.append second).append third).append fourth).append fifth).append sixth
    · rw [assignPC, pcE, BitVec.add_assoc]; rfl
    · change ((assign e (.gpr 25) _).readReg64 (.gpr 25)).toNat = _
      rw [slot (by decide)]
      have word : remaining.toNat = (s.readReg64 .x20).toNat - (s.readReg64 .x23).toNat := by
        change (s.readReg64 .x20 - s.readReg64 .x23).toNat = _
        apply BitVec.toNat_sub_of_le
        exact Nat.le_of_lt (Nat.lt_of_not_ge complete)
      by_cases small : remaining.toNat < 65536 <;> simp [small, ← word] <;> omega
    · intro r distinct9 distinct25
      rw [show next.readReg64 (.gpr r) = e.readReg64 (.gpr r) from assignOther e _ distinct25,
        compareReg, show d.readReg64 (.gpr r) = c.readReg64 (.gpr r) from assignOther c 65536#64 distinct9,
        show c.readReg64 (.gpr r) = b.readReg64 (.gpr r) from assignOther b _ distinct25]
      rfl

theorem replay_chunk_gate {base : Addr} {s : State} (image : Loaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 152#64) :
    ∃ next trace,
      LocalPath base (if (s.readReg64 .x20).toNat ≤ (s.readReg64 .x23).toNat then 2 else 6) trace s next ∧
      next.pc = (if (s.readReg64 .x20).toNat ≤ (s.readReg64 .x23).toNat then base + 424#64 else base + 176#64) ∧
      (if (s.readReg64 .x20).toNat ≤ (s.readReg64 .x23).toNat then True
       else (next.readReg64 .x25).toNat =
        min ((s.readReg64 .x20).toNat - (s.readReg64 .x23).toNat) 65536) ∧
      next.mem = s.mem ∧ next.sp = s.sp ∧ next.status = s.status ∧
      (∀ i : BitVec 5, i ≠ 9#5 → i ≠ 25#5 → next.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  obtain ⟨next, path, finish, width, mem, sp, live, kept⟩ := replay_chunk_gate_observed image running pc
  exact ⟨next, _, path, finish, width, mem, sp, live, kept⟩

end Snappy.FrameCompress.ARM64
