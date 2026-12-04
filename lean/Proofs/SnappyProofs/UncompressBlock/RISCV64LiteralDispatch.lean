import SnappyProofs.UncompressBlock.RISCV64Literal
import SnappyProofs.UncompressBlock.RISCV64Tag

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event afterBranch afterBranchView afterJump)

theorem Position.same {call : Invocation} {before after : View} {consumed : Nat} {produced : ByteArray}
    (p : Position call before consumed produced) (live : Live call after) (memory : after.memory = before.memory)
    (keep : ∀ r, r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ PreservedRegister r →
      after.registers.reg r = before.registers.reg r) : Position call after consumed produced := by
  refine ⟨live, p.inputBound, p.outputBound, (keep 12 (by simp)).trans p.source,
    (keep 13 (by simp)).trans p.inputEnd, (keep 14 (by simp)).trans p.outputBase,
    (keep 15 (by simp)).trans p.outputEnd, (keep 16 (by simp)).trans p.output, ?_, ?_⟩
  · rw [memory]
    exact p.initialized
  · intro r saved
    exact (keep r (by simp [saved])).trans (p.abi r saved)

private def cursorOrSaved (r : Reg) : Prop :=
  r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ PreservedRegister r

private theorem scratch_ne {r dst : Reg} (keep : cursorOrSaved r) (scratch : ¬cursorOrSaved dst) : r ≠ dst :=
  fun same => scratch (same ▸ keep)

theorem replay_literal_dispatch {call : Invocation} {current : View} {consumed : Nat}
    {produced : ByteArray} (entry : Entry call) (p : Position call current consumed produced)
    (pc : current.registers.pc = addressAt call.place.code 32) (tag : UInt8)
    (tagWord : current.registers.reg 17 = tag.toBitVec.zeroExtend 64) :
    ∃ next trace, trace.length = 3 ∧ trace = [scheduled call.place.code 32, scheduled call.place.code 36, scheduled call.place.code 40] ∧ ScopedPath call.place trace current.machine next.machine ∧
      Position call next consumed produced ∧
      next.registers.pc = addressAt call.place.code (if tag.toNat / 4 < 60 then 44 else 48) ∧
      next.registers.reg 6 = BitVec.ofNat 64 (tag.toNat / 4) := by
  let n := BitVec.ofNat 64 (tag.toNat / 4)
  have small : tag.toNat / 4 < 2 ^ 64 := by
    have h := tag.toBitVec.isLt
    change tag.toNat < 2 ^ 8 at h
    omega
  have shift := replay_srli 6 17 2 (offset := 32) ⟨rfl, rfl, rfl, rfl⟩ entry p.machine pc
  have value : current.registers.reg 17 >>> (2 : BitVec 6).toNat = n := by
    rw [tagWord]
    apply BitVec.eq_of_toNat_eq
    simp [n, BitVec.toNat_ushiftRight, BitVec.zeroExtend, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt small]
  dsimp only at shift
  rw [value] at shift
  let shifted := writeView current 4 6 n
  have pc36 : shifted.registers.pc = addressAt call.place.code 36 := by
    rw [writeView_pc, pc]
    exact address_add _ 32 4
  have setLimit := replay_immediate 7 0 60 .ADDI (offset := 36) ⟨rfl, rfl, rfl, rfl⟩ entry
    (current := shifted) shift.2 pc36
  let limit := writeView shifted 4 7 60
  have pc40 : limit.registers.pc = addressAt call.place.code 40 := by
    rw [writeView_pc, pc36]
    exact address_add _ 36 4
  have target : limit.registers.pc + (8 : BitVec 13).signExtend 64 = addressAt call.place.code 48 := by
    rw [pc40]
    exact address_add _ 40 8
  let wide := branchTaken .BGEU (limit.registers.reg 6) (limit.registers.reg 7)
  let final : View := ⟨afterBranch limit.machine limit.registers wide 8,
    afterBranchView limit.registers wide 8, limit.memory⟩
  have branch := replay_branch 6 7 8 .BGEU (offset := 40) ⟨rfl, rfl, rfl, rfl⟩ entry
    (current := limit) setLimit.2 pc40 (evenAt entry target (by decide))
  have kind : limit.registers.reg 6 = n := by
    rw [writeView_other _ _ _ _ _ (by decide), writeView_dest _ _ _ _ (by decide)]
  have taken : wide = decide (60 ≤ tag.toNat / 4) := by
    unfold wide branchTaken
    rw [kind, writeView_dest _ _ _ _ (by decide)]
    change decide (60 ≤ n.toNat) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  refine ⟨final, _, rfl, ?_, (shift.1.append setLimit.1).append branch.1, ?_, ?_, kind⟩
  · have first := scheduled_at (data := []) pc rfl
    have middle := scheduled_at (data := []) pc36 rfl
    have last := scheduled_at (data := []) pc40 rfl
    rw [first, middle]
    change [scheduled call.place.code 32, scheduled call.place.code 36, observed limit.registers (exactSite 40)] = _
    rw [last]
  · apply p.same branch.2 rfl
    intro r keep
    change limit.registers.reg r = _
    rw [writeView_other _ _ _ _ _ (scratch_ne keep (by unfold cursorOrSaved; decide)),
      writeView_other _ _ _ _ _ (scratch_ne keep (by unfold cursorOrSaved; decide))]
  · change (if wide then limit.registers.pc + 8#64 else limit.registers.pc + 4#64) = _
    rw [taken]
    by_cases narrow : tag.toNat / 4 < 60
    · have notWide : decide (60 ≤ tag.toNat / 4) = false := by simp [Nat.not_le_of_lt narrow]
      rw [notWide, ite_eq_left narrow, pc40]
      exact address_add _ 40 4
    · have yesWide : decide (60 ≤ tag.toNat / 4) = true := by simp [Nat.le_of_not_gt narrow]
      rw [yesWide, ite_eq_right narrow]
      exact target

set_option maxHeartbeats 1000000 in
theorem replay_short_literal_length {call : Invocation} {current : View} {consumed count : Nat}
    {produced : ByteArray} (entry : Entry call) (p : Position call current consumed produced)
    (pc : current.registers.pc = addressAt call.place.code 44)
    (countWord : current.registers.reg 6 = BitVec.ofNat 64 count) :
    ∃ next trace, trace.length = 2 ∧ trace = [scheduled call.place.code 44, scheduled call.place.code 46] ∧ ScopedPath call.place trace current.machine next.machine ∧
      Position call next consumed produced ∧ next.registers.pc = addressAt call.place.code 88 ∧
      next.registers.reg 6 = BitVec.ofNat 64 (count + 1) := by
  let added := writeView current 2 6 (current.registers.reg 6 + 1)
  have advance := replay_addi_compressed 6 1 (offset := 44) ⟨rfl, rfl, rfl, rfl⟩ entry p.machine pc
  have pc46 : added.registers.pc = addressAt call.place.code 46 := by
    rw [writeView_pc, pc]
    exact address_add _ 44 2
  have target : added.registers.pc + (jumpDisplacement 21).signExtend 64 = addressAt call.place.code 88 := by
    rw [pc46]
    exact address_add _ 46 42
  have jump := replay_jump 21 (offset := 46) ⟨rfl, rfl, rfl, rfl⟩ entry
    (current := added) advance.2 pc46 (evenAt entry target (by decide))
  dsimp only at jump
  rw [target] at jump
  let final : View := ⟨afterJump added.machine added.registers (addressAt call.place.code 88),
    { added.registers with pc := addressAt call.place.code 88 }, added.memory⟩
  refine ⟨final, _, rfl, ?_, advance.1.append jump.1, ?_, rfl, ?_⟩
  · rw [scheduled_at (data := []) pc rfl, scheduled_at (data := []) pc46 rfl]
    rfl
  · have liveFinal : Live call final := jump.2
    apply p.same liveFinal rfl
    intro r keep
    change added.registers.reg r = _
    exact writeView_other current 2 6 _ r (scratch_ne keep (by unfold cursorOrSaved; decide))
  · change added.registers.reg 6 = _
    rw [writeView_dest _ _ _ _ (by decide), countWord, BitVec.ofNat_add]
    rfl

end Snappy.UncompressBlock.RISCV64
