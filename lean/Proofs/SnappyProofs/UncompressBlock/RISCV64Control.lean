import SnappyProofs.UncompressBlock.RISCV64Steps
import SnappyProofs.ReadLength.RISCV64Transfer

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (afterBranch afterBranchView afterBranch_agrees afterBranch_system afterBranch_mem
  retireBranch afterJump afterJump_agrees afterJump_keeps run_JAL_zero returnRun returnTarget)

theorem replay_branch {call : Invocation} {current : View} {offset : Nat}
    (left right : Reg) (immediate : BitVec 13) (relation : bop)
    (encoding : AtEncoding offset 4 (.BTYPE (immediate, .Regidx right, .Regidx left, relation)))
    (entry : Entry call) (live : Live call current)
    (pc : current.registers.pc = call.place.code + BitVec.ofNat 64 offset)
    (targetEven : Sail.BitVec.access (current.registers.pc + immediate.signExtend 64) 0 = 0#1) :
    let taken := branchTaken relation (current.registers.reg left) (current.registers.reg right)
    let final := afterBranch current.machine current.registers taken (immediate.signExtend 64)
    let registers := afterBranchView current.registers taken (immediate.signExtend 64)
    ScopedPath call.place [observed current.registers (exactSite offset)] current.machine final ∧
      Live call ⟨final, registers, current.memory⟩ := by
  have profile := live.profile entry
  have same := SystemRegistersAgree.setNextPC current.machine (current.registers.pc + 4#64) .misa
    (by unfold IsSystemRegister; decide +kernel)
  have ran := retireBranch current.machine current.registers live.registers
    left right immediate relation _ targetEven (same.trans profile.misaValue) (by decide +kernel)
  exact ⟨ScopedPath.noData entry (encoding.retired entry live pc ran) (by rw [encoding.exact]; rfl)
    (by cases branchTaken relation (current.registers.reg left) (current.registers.reg right) <;> rfl),
    live.readOnly (afterBranch_agrees live.registers _ _) (afterBranch_system _ _ _ _) (afterBranch_mem _ _ _ _)⟩

def jumpDisplacement (immediate : BitVec 11) : BitVec 21 := (immediate ++ 0#1).signExtend 21

theorem replay_jump {call : Invocation} {current : View} {offset : Nat} (immediate : BitVec 11)
    (encoding : AtEncoding offset 2 (.C_J immediate)) (entry : Entry call) (live : Live call current)
    (pc : current.registers.pc = call.place.code + BitVec.ofNat 64 offset)
    (targetEven : Sail.BitVec.access (current.registers.pc + (jumpDisplacement immediate).signExtend 64) 0 = 0#1) :
    let target := current.registers.pc + (jumpDisplacement immediate).signExtend 64
    let final := afterJump current.machine current.registers target
    ScopedPath call.place [observed current.registers (exactSite offset)] current.machine final ∧
      Live call ⟨final, { current.registers with pc := target }, current.memory⟩ := by
  let next := current.registers.pc + BitVec.ofNat 64 2
  let target := current.registers.pc + (jumpDisplacement immediate).signExtend 64
  let prepare := setNextPC current.machine next
  have profile := live.profile entry
  have enabled := (SystemRegistersAgree.setNextPC current.machine next .misa
    (by unfold IsSystemRegister; decide +kernel)).trans profile.misaValue
  have nextPC : prepare.regs.get? .nextPC = some next := by simp [prepare, setNextPC]
  have execute := run_JAL_zero prepare current.registers (live.registers.next next)
    (jumpDisplacement immediate) next _ nextPC targetEven enabled (by decide +kernel)
  have newPC : (setNextPC prepare target).regs.get? .nextPC = some target := by simp [setNextPC]
  have expand : (executeSupported (.C_J immediate)).run prepare =
      .ok (.ExecuteAs (.JAL (jumpDisplacement immediate, .Regidx 0))) prepare := rfl
  have ran : (retireScalar 2 (.C_J immediate)).run current.machine =
      .ok true (afterJump current.machine current.registers target) :=
    run_retireScalar_expanded _ _ _ live.registers 2 _ _ target expand execute newPC
  have keeps := afterJump_keeps current.machine current.registers target
  exact ⟨ScopedPath.noData entry (encoding.retired entry live pc ran) (by rw [encoding.exact]; rfl) rfl,
    live.readOnly (afterJump_agrees live.registers target) keeps.2 keeps.1⟩

theorem replay_return {call : Invocation} {current : View} {offset : Nat}
    (encoding : AtEncoding offset 2 (.C_JR (.Regidx 1)))
    (entry : Entry call) (live : Live call current)
    (pc : current.registers.pc = call.place.code + BitVec.ofNat 64 offset) :
    let target := returnTarget current.registers
    let final := afterJump current.machine current.registers target
    ScopedPath call.place [observed current.registers (exactSite offset)] current.machine final ∧
      Live call ⟨final, { current.registers with pc := target }, current.memory⟩ := by
  have profile := live.profile entry
  obtain ⟨middle, retired, endPC⟩ := returnRun live.registers profile.misaValue profile.privilege profile.security
  subst middle
  have keeps := afterJump_keeps current.machine current.registers (returnTarget current.registers)
  exact ⟨ScopedPath.noData entry (encoding.retired entry live pc retired) (by rw [encoding.exact]; rfl) rfl,
    live.readOnly (afterJump_agrees live.registers _) keeps.2 keeps.1⟩

end Snappy.UncompressBlock.RISCV64
