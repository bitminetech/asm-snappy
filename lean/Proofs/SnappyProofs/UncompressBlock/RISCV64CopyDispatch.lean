import SnappyProofs.UncompressBlock.RISCV64LiteralDispatch

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event afterBranch afterBranchView)

private theorem keepWord {r : Reg}
    (keep : r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ PreservedRegister r) : r ≠ 7 := by
  intro equal
  subst r
  exact (by decide : ¬_) keep

theorem replay_copy_dispatch {call : Invocation} {current : View} {consumed kind : Nat} {produced : ByteArray}
    (entry : Entry call) (p : Position call current consumed produced)
    (pc : current.registers.pc = addressAt call.place.code 126)
    (kindWord : current.registers.reg 5 = BitVec.ofNat 64 kind) (kindBound : kind < 4) :
    ∃ next trace, trace.length = 2 ∧ trace = [scheduled call.place.code 126, scheduled call.place.code 128] ∧ ScopedPath call.place trace current.machine next.machine ∧
      Position call next consumed produced ∧
      next.registers.pc = addressAt call.place.code (if kind = 1 then 132 else 164) ∧
      next.registers.reg 5 = current.registers.reg 5 ∧ next.registers.reg 17 = current.registers.reg 17 := by
  let marker := writeView current 2 7 1
  have setTag := replay_li_compressed 7 1 (offset := 126) ⟨rfl, rfl, rfl, rfl⟩ entry p.machine pc
  have pc128 : marker.registers.pc = addressAt call.place.code 128 := by
    rw [writeView_pc, pc]
    exact address_add _ 126 2
  have target : marker.registers.pc + (36 : BitVec 13).signExtend 64 = addressAt call.place.code 164 := by
    rw [pc128]
    exact address_add _ 128 36
  let wide := branchTaken .BNE (marker.registers.reg 5) (marker.registers.reg 7)
  let next : View := ⟨afterBranch marker.machine marker.registers wide 36,
    afterBranchView marker.registers wide 36, marker.memory⟩
  have branch := replay_branch 5 7 36 .BNE (offset := 128) ⟨rfl, rfl, rfl, rfl⟩ entry
    (current := marker) setTag.2 pc128 (evenAt entry target (by decide))
  have compare : wide = decide (kind ≠ 1) := by
    unfold wide branchTaken
    rw [writeView_other _ _ _ _ _ (by decide), kindWord, writeView_dest _ _ _ _ (by decide)]
    change Bool.not (BitVec.ofNat 64 kind == 1#64) = _
    by_cases small : kind = 1
    · rw [small, decide_eq_false (fun ne => ne rfl)]
      rfl
    · have unequal : BitVec.ofNat 64 kind ≠ 1#64 := by
        intro same
        have numeric := congrArg BitVec.toNat same
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : kind < 2 ^ 64)] at numeric
        exact small numeric
      have comparison : (BitVec.ofNat 64 kind == 1#64) = false := by
        cases h : (BitVec.ofNat 64 kind == 1#64)
        · rfl
        · exact False.elim (unequal (beq_iff_eq.mp h))
      rw [comparison, decide_eq_true small]
      rfl
  have live : Live call next := branch.2
  refine ⟨next, _, rfl, ?_, setTag.1.append branch.1, ?_, ?_,
    writeView_other current 2 7 1 5 (by decide), writeView_other current 2 7 1 17 (by decide)⟩
  · rw [scheduled_at (data := []) pc rfl, scheduled_at (data := []) pc128 rfl]
    rfl
  · apply p.same live rfl
    intro r keep
    change marker.registers.reg r = _
    exact writeView_other current 2 7 1 r (keepWord keep)
  · change (if wide then marker.registers.pc + 36#64 else marker.registers.pc + 4#64) = _
    rw [compare]
    by_cases equal : kind = 1
    · rw [decide_eq_false (fun ne : kind ≠ 1 => ne equal), ite_eq_left equal, pc128]
      exact address_add _ 128 4
    · rw [decide_eq_true equal, ite_eq_right equal]
      exact target

end Snappy.UncompressBlock.RISCV64
