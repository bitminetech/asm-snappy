import SnappyProofs.UncompressBlock.RISCV64CopyDispatch
import SnappyProofs.UncompressBlock.RISCV64CopyArithmetic

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event afterBranch afterBranchView)

def copyWideDispatchSchedule (base : Addr) : List Event :=
  [scheduled base 164, scheduled base 168, scheduled base 170, scheduled base 174, scheduled base 176]

set_option maxHeartbeats 1500000 in
theorem replay_copy_wide_dispatch {call : Invocation} {current : View} {consumed : Nat} {produced : ByteArray}
    (entry : Entry call) (p : Position call current consumed produced)
    (pc : current.registers.pc = addressAt call.place.code 164) (tag : UInt8)
    (tagWord : current.registers.reg 17 = tag.toBitVec.zeroExtend 64)
    (kindWord : current.registers.reg 5 = BitVec.ofNat 64 (tag.toNat % 4))
    (notOne : tag.toNat % 4 ≠ 1) :
    ∃ next trace, trace.length = 5 ∧ trace = copyWideDispatchSchedule call.place.code ∧ ScopedPath call.place trace current.machine next.machine ∧
      Position call next consumed produced ∧
      next.registers.pc = addressAt call.place.code (if tag.toNat % 4 = 2 then 180 else 202) ∧
      next.registers.reg 6 = BitVec.ofNat 64 (copyTagLen tag.toNat) ∧
      next.registers.reg 29 = BitVec.ofNat 64 (call.place.source.size - consumed) ∧
      next.registers.reg 7 = 2 := by
  let shr := writeView current 4 6 (current.registers.reg 17 >>> 2)
  have sh := replay_srli 6 17 2 (offset := 164) ⟨rfl, rfl, rfl, rfl⟩ entry p.machine pc
  have pc168 : shr.registers.pc = addressAt call.place.code 168 := by
    rw [writeView_pc, pc]
    exact address_add _ 164 4
  let count := writeView shr 2 6 (shr.registers.reg 6 + 1)
  have add := replay_addi_compressed 6 1 (offset := 168) ⟨rfl, rfl, rfl, rfl⟩ entry
    (current := shr) sh.2 pc168
  have pc170 : count.registers.pc = addressAt call.place.code 170 := by
    rw [writeView_pc, pc168]
    exact address_add _ 168 2
  let difference := writeView count 4 29 (count.registers.reg 13 - count.registers.reg 12)
  have sub := replay_binary 29 13 12 .SUB (offset := 170) ⟨rfl, rfl, rfl, rfl⟩ entry
    (current := count) add.2 pc170
  have pc174 : difference.registers.pc = addressAt call.place.code 174 := by
    rw [writeView_pc, pc170]
    exact address_add _ 170 4
  let marker := writeView difference 2 7 2
  have mark := replay_li_compressed 7 2 (offset := 174) ⟨rfl, rfl, rfl, rfl⟩ entry
    (current := difference) sub.2 pc174
  have pc176 : marker.registers.pc = addressAt call.place.code 176 := by
    rw [writeView_pc, pc174]
    exact address_add _ 174 2
  have target : marker.registers.pc + (26 : BitVec 13).signExtend 64 = addressAt call.place.code 202 := by
    rw [pc176]
    exact address_add _ 176 26
  let wide := branchTaken .BNE (marker.registers.reg 5) (marker.registers.reg 7)
  let next : View := ⟨afterBranch marker.machine marker.registers wide 26,
    afterBranchView marker.registers wide 26, marker.memory⟩
  have branch := replay_branch 5 7 26 .BNE (offset := 176) ⟨rfl, rfl, rfl, rfl⟩ entry
    (current := marker) mark.2 pc176 (evenAt entry target (by decide))
  have unchanged (r : Reg) (six : r ≠ 6) (seven : r ≠ 7) (field : r ≠ 29) :
      marker.registers.reg r = current.registers.reg r := by
    rw [writeView_other _ _ _ _ _ seven, writeView_other _ _ _ _ _ field,
      writeView_other _ _ _ _ _ six, writeView_other _ _ _ _ _ six]
  have compare : wide = decide (tag.toNat % 4 ≠ 2) := by
    unfold wide branchTaken
    rw [unchanged 5 (by decide) (by decide) (by decide), kindWord, writeView_dest _ _ _ _ (by decide)]
    change Bool.not (BitVec.ofNat 64 (tag.toNat % 4) == 2#64) = _
    by_cases small : tag.toNat % 4 = 2
    · rw [small, decide_eq_false (fun ne => ne rfl)]
      rfl
    · have unequal : BitVec.ofNat 64 (tag.toNat % 4) ≠ 2#64 := by
        intro same
        have numeric := congrArg BitVec.toNat same
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tag.toNat % 4 < 2 ^ 64)] at numeric
        exact small numeric
      have eqFalse : (BitVec.ofNat 64 (tag.toNat % 4) == 2#64) = false := by
        cases eq : (BitVec.ofNat 64 (tag.toNat % 4) == 2#64)
        · rfl
        · exact False.elim (unequal (beq_iff_eq.mp eq))
      rw [eqFalse, decide_eq_true small]
      rfl
  have live : Live call next := branch.2
  refine ⟨next, _, rfl, ?_, (((sh.1.append add.1).append sub.1).append mark.1).append branch.1, ?_, ?_, ?_, ?_, ?_⟩
  · change [observed current.registers (exactSite 164), observed shr.registers (exactSite 168),
      observed count.registers (exactSite 170), observed difference.registers (exactSite 174),
      observed marker.registers (exactSite 176)] = _
    rw [scheduled_at (data := []) pc rfl, scheduled_at (data := []) pc168 rfl, scheduled_at (data := []) pc170 rfl,
      scheduled_at (data := []) pc174 rfl, scheduled_at (data := []) pc176 rfl]
    rfl
  · apply p.same live rfl
    intro r keep
    have avoid (n : Reg) (scratch : ¬(n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ PreservedRegister n)) :
        r ≠ n := by
      intro same
      subst r
      exact scratch keep
    exact unchanged r (avoid 6 (by decide)) (avoid 7 (by decide)) (avoid 29 (by decide))
  · change (if wide then marker.registers.pc + 26#64 else marker.registers.pc + 4#64) = _
    rw [compare]
    by_cases equal : tag.toNat % 4 = 2
    · rw [decide_eq_false (fun ne : tag.toNat % 4 ≠ 2 => ne equal), ite_eq_left equal, pc176]
      exact address_add _ 176 4
    · rw [decide_eq_true equal, ite_eq_right equal]
      exact target
  · change marker.registers.reg 6 = _
    rw [writeView_other _ _ _ _ _ (by decide), writeView_other _ _ _ _ _ (by decide),
      writeView_dest _ _ _ _ (by decide), writeView_dest _ _ _ _ (by decide), tagWord]
    exact copy_wide_count tag notOne
  · change marker.registers.reg 29 = _
    rw [writeView_other _ _ _ _ _ (by decide), writeView_dest _ _ _ _ (by decide)]
    have plain (r : Reg) (safe : r ≠ 6) : count.registers.reg r = current.registers.reg r := by
      rw [writeView_other _ _ _ _ _ safe, writeView_other _ _ _ _ _ safe]
    rw [plain 12 (by decide), plain 13 (by decide), p.source, p.inputEnd]
    apply BitVec.eq_of_toNat_eq
    rw [distance_nat _ p.inputBound (by have := entry.sourceEnd; omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := entry.sourceEnd; omega)]
  · exact writeView_dest difference 2 7 2 (by decide)

end Snappy.UncompressBlock.RISCV64
