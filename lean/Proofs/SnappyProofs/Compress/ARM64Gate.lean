import SnappyProofs.Compress.ARM64Bounds
import SnappyProofs.Compress.ARM64Scalar
import SnappyProofs.Compress.ARM64Schedule

namespace Snappy.Compress.ARM64

open Arm64
open Snappy.CompressSize (divSixShiftAdd)

theorem eval_branch_below (base : Addr) (s : State) (left right off delta low high : Addr)
    (pc : (compare s left right).pc = base + off) (lowPC : off + delta = low)
    (highPC : off + 4#64 = high) :
    (program base).evalInst (.bCond .CC delta) (compare s left right) =
      (compare s left right).setPC (base + if left.toNat < right.toNat then low else high) := by
  rw [eval_branch]
  have carry : (compare s left right).pstate.c = decide (right.toNat ≤ left.toNat) := carryGE _ _
  by_cases below : left.toNat < right.toNat
  · simp [ConditionHolds, carry, Nat.not_le.mpr below, below, pc, BitVec.add_assoc, lowPC]
  · simp [ConditionHolds, carry, Nat.le_of_not_gt below, below, pc, BitVec.add_assoc, highPC]

def maskSize (s : State) : State :=
  (s.setPState { n := ((s.readReg64 .x20).msb && (0xffffffff00000000#64).msb),
                 z := (s.readReg64 .x20 &&& 0xffffffff00000000#64 == 0#64) }).advancePC

theorem replay_size_mask {base : Addr} {s : State} (loaded : Loaded base s.mem)
    (live : s.status = .Running) (pc : s.pc = base + 48#64) :
    ∃ after trace, WrapperSteps base 2 trace s after ∧
      after.pc = base + (if (s.readReg64 .x20).toNat < 2 ^ 32 then 56#64 else 248#64) ∧
      after.mem = s.mem ∧ after.regs = s.regs ∧ after.sp = s.sp ∧ after.status = s.status ∧ trace = fetches base [48, 52] := by
  let tested := maskSize s
  let after := tested.setPC (base + if (s.readReg64 .x20).toNat < 2 ^ 32 then 56#64 else 248#64)
  have pcTested : tested.pc = base + 52#64 := by
    simp [tested, maskSize, State.setPState, State.advancePC, pc, BitVec.add_assoc]
  have first := WrapperSteps.oneAs ⟨12, by decide⟩ pc (by decide +kernel) loaded live
    (show (program base).evalInst (.logicalImm .W64 .ANDS .xzr .x20 0xffffffff00000000#64) s = tested by
      simp [Program.evalInst, execInstWithSvc, execLogicalImm, evalLogical, State.readReg, State.writeReg,
        State.writeReg64, tested, maskSize])
  have branch : (program base).evalInst (.bCond .NE 196#64) tested = after := by
    rw [eval_branch]
    have zero : tested.pstate.z = decide ((s.readReg64 .x20).toNat < 2 ^ 32) := guard_high (s.readReg64 .x20)
    by_cases small : (s.readReg64 .x20).toNat < 2 ^ 32 <;>
      simp [after, ConditionHolds, zero, small, pcTested, BitVec.add_assoc]
  have second := WrapperSteps.oneAs ⟨13, by decide⟩ pcTested (by decide +kernel) loaded live branch
  refine ⟨after, _, first.append second, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp [instructionAccess, fetches, fetchAt, pc, pcTested]

end Snappy.Compress.ARM64
