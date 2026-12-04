import SnappyProofs.UncompressBlock.RISCV64CopyDispatch

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event afterBranch afterBranchView)

theorem replay_copy_one_check {call : Invocation} {current : View} {consumed : Nat} {produced : ByteArray}
    (entry : Entry call) (p : Position call current consumed produced)
    (pc : current.registers.pc = addressAt call.place.code 132) :
    ∃ next trace, trace.length = 1 ∧ trace = [scheduled call.place.code 132] ∧ ScopedPath call.place trace current.machine next.machine ∧
      Position call next consumed produced ∧ next.registers.reg 17 = current.registers.reg 17 ∧
      (if consumed < call.place.source.size then next.registers.pc = addressAt call.place.code 136
        else AtRefusal call next) := by
  have target : current.registers.pc + (166 : BitVec 13).signExtend 64 = addressAt call.place.code 298 := by
    rw [pc]
    exact address_add _ 132 166
  let taken := branchTaken .BGEU (current.registers.reg 12) (current.registers.reg 13)
  let next : View := ⟨afterBranch current.machine current.registers taken 166,
    afterBranchView current.registers taken 166, current.memory⟩
  have branch := replay_branch 12 13 166 .BGEU (offset := 132) ⟨rfl, rfl, rfl, rfl⟩ entry
    p.machine pc (evenAt entry target (by decide))
  have live : Live call next := branch.2
  have position : Position call next consumed produced := p.same live rfl (fun _ _ => rfl)
  have test : taken = decide (¬consumed < call.place.source.size) := by
    unfold taken branchTaken
    change decide ((current.registers.reg 13).toNat ≤ (current.registers.reg 12).toNat) = _
    by_cases available : consumed < call.place.source.size
    · rw [decide_eq_false (Nat.not_le_of_lt ((p.source_order entry).mpr available)),
        decide_eq_false (fun no => no available)]
    · have past := Nat.le_of_not_gt (fun lt => available ((p.source_order entry).mp lt))
      rw [decide_eq_true past, decide_eq_true available]
  refine ⟨next, _, rfl, congrArg (· :: []) (scheduled_at (data := []) pc rfl), branch.1, position, rfl, ?_⟩
  by_cases available : consumed < call.place.source.size
  · rw [ite_eq_left available]
    change (if taken then current.registers.pc + 166#64
      else current.registers.pc + 4#64) = _
    rw [test, decide_eq_false (fun no => no available), pc]
    exact address_add _ 132 4
  · rw [ite_eq_right available]
    refine ⟨?_, live, position.abi⟩
    change (if taken then current.registers.pc + 166#64
      else current.registers.pc + 4#64) = _
    rw [test, decide_eq_true available]
    exact target

end Snappy.UncompressBlock.RISCV64
