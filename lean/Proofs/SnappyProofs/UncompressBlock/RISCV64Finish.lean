import SnappyProofs.UncompressBlock.RISCV64Policy
import SnappyProofs.UncompressBlock.RISCV64Schedule
import SnappyProofs.UncompressBlock.RISCV64Control
import SnappyProofs.UncompressBlock.RISCV64RegisterSteps

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event afterWriteView returnTarget returnTarget_eq afterJump
  afterBranch afterBranchView)

def statusSchedule (base : Addr) (ok : Bool) : List Event :=
  [scheduled base (statusOffset ok), scheduled base (statusOffset ok + 2)]

private theorem status_encodings (ok : Bool) :
    AtEncoding (statusOffset ok) 2 (.C_LI (statusWord ok, .Regidx 10)) ∧
    AtEncoding (statusOffset ok + 2) 2 (.C_JR (.Regidx 1)) := by
  cases ok <;> exact ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem replay_status {call : Invocation} {current : View} (ok : Bool)
    (entry : Entry call) (live : Live call current)
    (pc : current.registers.pc = call.place.code + BitVec.ofNat 64 (statusOffset ok))
    (link : current.registers.reg 1 = call.start.registers.reg 1) :
    ∃ final trace, trace.length = 2 ∧ trace = statusSchedule call.place.code ok ∧ ScopedPath call.place trace current.machine final.machine ∧ Live call final ∧
      final.registers.pc = call.start.registers.reg 1 ∧ final.registers.reg 10 = statusValue ok ∧
      final.memory = current.memory ∧
      (∀ r, r ≠ 10 → final.registers.reg r = current.registers.reg r) := by
  have first := replay_li_compressed 10 (statusWord ok) (status_encodings ok).1 entry live pc
  let value := (statusWord ok).signExtend 12 |>.signExtend 64
  let prepared := writeView current 2 10 value
  have nextPC : prepared.registers.pc = call.place.code + BitVec.ofNat 64 (statusOffset ok + 2) := by
    simp [prepared, writeView, afterWriteView, pc, BitVec.ofNat_add, BitVec.add_assoc]
  have second := replay_return (status_encodings ok).2 entry (current := prepared) first.2 nextPC
  let final : View := ⟨afterJump prepared.machine prepared.registers (returnTarget prepared.registers),
    { prepared.registers with pc := returnTarget prepared.registers }, prepared.memory⟩
  have preparedLink : prepared.registers.reg 1 = call.start.registers.reg 1 := by
    change (current.registers.put 10 value).reg 1 = _
    rw [reg_put]
    exact link
  have aligned : (prepared.registers.reg 1).toNat % 2 = 0 := by rw [preparedLink]; exact entry.linkAlignment
  refine ⟨final, _, rfl, ?_, first.1.append second.1, second.2, ?_, ?_, rfl, ?_⟩
  · have start := scheduled_at (data := []) pc (by rw [(status_encodings ok).1.exact]; rfl)
    have last := scheduled_at (data := []) nextPC (by rw [(status_encodings ok).2.exact]; rfl)
    rw [start, last]
    rfl
  · exact (returnTarget_eq prepared.registers aligned).trans preparedLink
  · change (current.registers.put 10 value).reg 10 = statusValue ok
    rw [reg_put]
    cases ok <;> rfl
  · intro r other
    change (current.registers.put 10 value).reg r = current.registers.reg r
    rw [reg_put]
    by_cases zero : r = 0
    · subst r
      rfl
    · rw [ite_eq_right zero, ite_eq_right other]

private theorem finalGuard : AtEncoding 290 4 (.BTYPE (8, .Regidx 15, .Regidx 16, .BNE)) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem replay_finish {call : Invocation} {current : View}
    (entry : Entry call) (live : Live call current)
    (pc : current.registers.pc = call.place.code + 290#64)
    (link : current.registers.reg 1 = call.start.registers.reg 1) :
    ∃ final trace, trace.length = 3 ∧
      trace = scheduled call.place.code 290 :: statusSchedule call.place.code
        (current.registers.reg 16 == current.registers.reg 15) ∧ ScopedPath call.place trace current.machine final.machine ∧ Live call final ∧
      final.registers.pc = call.start.registers.reg 1 ∧
      final.registers.reg 10 = statusValue (current.registers.reg 16 == current.registers.reg 15) ∧
      final.memory = current.memory ∧
      (∀ r, r ≠ 10 → final.registers.reg r = current.registers.reg r) := by
  have target : current.registers.pc + (8 : BitVec 13).signExtend 64 = call.place.code + BitVec.ofNat 64 298 := by
    rw [pc, BitVec.add_assoc]
    rfl
  let taken := branchTaken .BNE (current.registers.reg 16) (current.registers.reg 15)
  let checked : View := ⟨afterBranch current.machine current.registers taken 8,
    afterBranchView current.registers taken 8, current.memory⟩
  have guard := replay_branch 16 15 8 .BNE finalGuard entry live pc (evenAt entry target (by decide))
  have chosenPC : checked.registers.pc = call.place.code + BitVec.ofNat 64 (statusOffset (!taken)) := by
    change (if taken then current.registers.pc + 8#64 else current.registers.pc + 4#64) = _
    cases taken <;> simp [pc, statusOffset, BitVec.add_assoc]
  have checkedLink : checked.registers.reg 1 = call.start.registers.reg 1 := link
  obtain ⟨final, rest, size, statusScheduleEq, path, finalLive, returned, status, memory, registers⟩ :=
    replay_status (!taken) entry (current := checked) guard.2 chosenPC checkedLink
  have reported : (!taken) = (current.registers.reg 16 == current.registers.reg 15) := by
    change (!(!(current.registers.reg 16 == current.registers.reg 15))) = _
    exact Bool.not_not _
  refine ⟨final, _, by simp [size], ?_, guard.1.append path, finalLive, returned, ?_, memory, registers⟩
  · rw [scheduled_at (data := []) pc (by rw [finalGuard.exact]; rfl), statusScheduleEq, reported]
    rfl
  · rwa [reported] at status

end Snappy.UncompressBlock.RISCV64
