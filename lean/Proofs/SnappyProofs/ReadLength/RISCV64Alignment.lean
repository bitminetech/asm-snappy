import SnappyProofs.ReadLength.RISCV64GroupPrefix

noncomputable section

namespace Snappy.ReadLength.RISCV64
open SnappyProofs.RISCV64Scalar

theorem pcEven_of_mod {pc : Addr} (even : pc.toNat % 2 = 0) : pcEven pc := by
  have low : pc.getLsbD 0 = false := by simp [BitVec.getLsbD, Nat.testBit_zero, even]
  have bit : pc[0] = false := (BitVec.getLsbD_eq_getElem (by decide : 0 < 64)).symm.trans low
  simp [pcEven, Sail.BitVec.access, bit]

theorem pcEven_offset {base delta : Addr} (even : base.toNat % 2 = 0)
    (offsetEven : delta.toNat % 2 = 0) : pcEven (base + delta) := by
  apply pcEven_of_mod
  rw [BitVec.toNat_add]
  change ((base.toNat + delta.toNat) % (2 ^ 64)) % 2 = 0
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, even, offsetEven]

theorem returnTarget_eq (s : CPU) (aligned : (s.reg 1#5).toNat % 2 = 0) :
    returnTarget s = s.reg 1#5 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have one : (1 : Addr) = 1#64 := by decide +kernel
  simp only [returnTarget, one, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases i with
  | zero =>
    have low : (s.reg 1#5).getLsbD 0 = false := by
      simp [BitVec.getLsbD, Nat.testBit_zero, aligned]
    have bit : (s.reg 1#5)[0] = false :=
      (BitVec.getLsbD_eq_getElem (by decide : 0 < 64)).symm.trans low
    simp [bit]
  | succ i =>
    have high : (1#64).getLsbD (i + 1) = false := by
      simp [BitVec.getLsbD, Nat.testBit_succ]
    simp [high]

end Snappy.ReadLength.RISCV64
