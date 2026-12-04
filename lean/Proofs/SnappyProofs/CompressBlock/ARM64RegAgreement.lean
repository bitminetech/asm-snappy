import SnappyProofs.CompressBlock.ARM64LiveOperands

namespace Snappy.CompressBlock.ARM64

set_option linter.unusedSimpArgs false

open Arm64

theorem Contains.union_left (a b : LiveMask) : Contains (a ||| b) a := by
  unfold Contains
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.getLsbD i <;> rfl

theorem Contains.union_right (a b : LiveMask) : Contains (a ||| b) b := by
  rw [BitVec.or_comm]
  exact Contains.union_left b a

theorem Contains.diff {future want write : LiveMask} (wanted : Contains future want)
    (off : want &&& write = 0) : Contains (future &&& (~~~write)) want := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i size
  have included := congrArg (fun v : LiveMask => v.getLsbD i) wanted
  have disjoint := congrArg (fun v : LiveMask => v.getLsbD i) off
  simp only [Contains, BitVec.getLsbD_and, BitVec.getLsbD_zero] at included disjoint
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
  simp only [size, decide_true, Bool.true_and]
  cases hw : want.getLsbD i <;> cases hf : future.getLsbD i <;> cases hx : write.getLsbD i <;>
    simp_all

private theorem one_bit (i j : Nat) (bound : j < 33) :
    (BitVec.ofNat 33 (1 <<< i)).getLsbD j = decide (j = i) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft]
  have one (k : Nat) : (1 : Nat).testBit k = decide (k = 0) := by
    cases k with
    | zero => decide
    | succ k => rw [Nat.testBit_succ]; simp
  rw [one]
  by_cases same : j = i
  · subst j; simp [bound]
  · by_cases older : i ≤ j
    · have nonzero : j - i ≠ 0 := by omega
      simp [bound, same, older, nonzero]
    · simp [bound, same, older]

private def regIndex : Reg → Option Nat
  | .gpr i => some i.toNat
  | .sp => some 32
  | .xzr => none

private theorem indicator (r : Reg) (i : Nat) (bound : i < 33) :
    (reg r).getLsbD i = decide (regIndex r = some i) := by
  cases r with
  | xzr => simp [reg, regIndex]
  | gpr idx =>
    change (BitVec.ofNat 33 (1 <<< idx.toNat)).getLsbD i = decide (some idx.toNat = some i)
    rw [one_bit _ _ bound]
    simp [eq_comm]
  | sp =>
    change (BitVec.ofNat 33 (1 <<< 32)).getLsbD i = decide (some 32 = some i)
    rw [one_bit _ _ bound]
    simp [eq_comm]

private theorem index_injective {a b : Reg} (same : regIndex a = regIndex b) : a = b := by
  cases a <;> cases b <;> simp [regIndex] at same ⊢
  · exact BitVec.eq_of_toNat_eq same
  · rename_i i
    have bound := i.isLt
    omega
  · rename_i i
    have bound := i.isLt
    omega

theorem reg_disjoint {r d : Reg} (different : r ≠ d) : reg r &&& reg d = 0 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  simp only [BitVec.getLsbD_and, show (0 : LiveMask).getLsbD i = false by simp, indicator _ _ hi]
  by_cases hit : regIndex r = some i
  · have other : regIndex d ≠ some i := fun h => different (index_injective (hit.trans h.symm))
    simp [hit, other]
  · simp [hit]

theorem reg_not_flags {r : Reg} (valid : r ≠ .gpr 31) : reg r &&& flags = 0 := by
  have flagsIndex : flags = reg (.gpr 31) := by decide +kernel
  rw [flagsIndex]
  exact reg_disjoint valid

theorem written_same (a b : State) (d : Reg) (v : Addr) :
    (a.writeReg64 d v).readReg64 d = (b.writeReg64 d v).readReg64 d := by
  cases d <;> simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  split <;> simp_all

theorem written_other (s : State) {d r : Reg} (different : r ≠ d) (v : Addr) :
    (s.writeReg64 d v).readReg64 r = s.readReg64 r := by
  cases d <;> cases r <;>
    simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write] at * <;> try contradiction
  rename_i dst src
  by_cases checked : dst = 31#5
  · simp [checked]
  · have no : src ≠ dst := fun equal => different equal
    simp [checked, no]

theorem RegistersAgree.write64 {a b : State} {future : LiveMask}
    (d : Reg) (valid : d ≠ .gpr 31) (v : Addr)
    (same : RegistersAgree a b (future &&& (~~~reg d))) :
    RegistersAgree (a.writeReg64 d v) (b.writeReg64 d v) future where
  value r want := by
    by_cases changed : r = d
    · subst r
      exact written_same _ _ _ _
    · rw [written_other a changed v, written_other b changed v]
      exact same.value r (want.diff (reg_disjoint changed))
  condition want := by
    change a.pstate = b.pstate
    exact same.condition (want.diff (by rw [BitVec.and_comm]; exact reg_not_flags valid))

theorem RegistersAgree.writeWidth {a b : State} {future : LiveMask}
    (d : Reg) (valid : d ≠ .gpr 31) (w : Width) (v : Addr)
    (same : RegistersAgree a b (future &&& (~~~reg d))) :
    RegistersAgree (a.writeReg w d v) (b.writeReg w d v) future :=
  same.write64 d valid _

theorem RegistersAgree.setFlags {a b : State} {future : LiveMask}
    (f : PState) (same : RegistersAgree a b (future &&& (~~~flags))) :
    RegistersAgree (a.setPState f) (b.setPState f) future where
  value r want := by
    by_cases dead : r = .gpr 31
    · subst r
      rfl
    · have unchanged := same.value r (want.diff (reg_not_flags dead))
      cases r <;> exact unchanged
  condition _ := rfl

theorem RegistersAgree.setPC {a b : State} {mask : LiveMask} (x y : Addr)
    (same : RegistersAgree a b mask) :
    RegistersAgree (a.setPC x) (b.setPC y) mask where
  value r want := by cases r <;> exact same.value _ want
  condition want := same.condition want

theorem RegistersAgree.advance {a b : State} {mask : LiveMask}
    (same : RegistersAgree a b mask) :
    RegistersAgree a.advancePC b.advancePC mask :=
  same.setPC _ _

theorem RegistersAgree.replaceMemory {a b : State} {mask : LiveMask} (m n : Memory)
    (same : RegistersAgree a b mask) :
    RegistersAgree (a.setMem m) (b.setMem n) mask where
  value r want := by cases r <;> exact same.value _ want
  condition want := same.condition want

theorem RegistersAgree.readWidth {a b : State} {mask : LiveMask} (same : RegistersAgree a b mask)
    (w : Width) (r : Reg) (want : Contains mask (reg r)) : a.readReg w r = b.readReg w r := by
  cases w <;> simp [State.readReg, State.readReg32, same.value r want]


end Snappy.CompressBlock.ARM64
