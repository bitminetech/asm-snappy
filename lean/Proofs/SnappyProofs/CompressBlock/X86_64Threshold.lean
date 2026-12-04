import SnappyProofs.CompressBlock.X86_64DataTrace
import SnappyProofs.CompressBlock.X86_64TableSizing

namespace Snappy.CompressBlock.X86_64

open X86

inductive Threshold where
  | below | atLeast | atMost
  deriving DecidableEq

def Threshold.condition : Threshold → Cc
  | .below => .b
  | .atLeast => .ae
  | .atMost => .be

def Threshold.holds : Threshold → Nat → Nat → Bool
  | .below, x, y => decide (x < y)
  | .atLeast, x, y => decide (y ≤ x)
  | .atMost, x, y => decide (x ≤ y)

private theorem compareZero (s : Cpu) (r : GPR) (value : Val) (length : Nat) :
    (sizeCompareImm s r value length).flags.zf = decide (s.regs.get r = value) := by
  rw [Bool.eq_iff_iff]
  simp only [sizeCompareImm, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero,
    Value.trunc_q, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro eq
    bv_omega
  · intro eq
    simp [eq]

private theorem condition_holds (test : Threshold) (s : Cpu) (r : GPR) (value : Val) (length : Nat) :
    test.condition.eval (sizeCompareImm s r value length).flags =
      test.holds (s.regs.get r).toNat value.toNat := by
  cases test
  · exact compareBorrow s r value length
  · simp only [Threshold.condition, Threshold.holds, Cc.eval, compareBorrow]
    exact Bool.eq_iff_iff.mpr (by simp)
  · simp only [Threshold.condition, Threshold.holds, Cc.eval, compareBorrow, compareZero]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_eq]
    omega

set_option linter.unusedSimpArgs false in
private theorem conditionBranch_eval (s : Cpu) (condition : Cc) (jump : Val) (length : Nat)
    (live : s.ms = none) (target : canonical (s.rip + BitVec.ofNat 64 length + jump) = true) :
    step ⟨.jcc condition jump, length⟩ s =
      tableAt s (if condition.eval s.flags then s.rip + BitVec.ofNat 64 length + jump
        else s.rip + BitVec.ofNat 64 length) := by
  cases flag : condition.eval s.flags <;> simp [step, Cpu.stopped, live, Op.lockIllegal, flag,
    Cpu.setRipChecked, Cpu.setRip, target, tableAt]

/-- A pair of fetched instructions compares the unsigned position or
length against an immediate and resolves the corresponding direct branch. -/
theorem threshold_step_observed {s : Cpu} {base : Val} (test : Threshold) (reg : GPR) (value jump : Val)
    (compareSite branchSite : Site) (compareLength branchLength : Nat)
    (hasCompare : siteAt compareSite.offset = some compareSite)
    (hasBranch : siteAt branchSite.offset = some branchSite)
    (compareEncoding : compareSite.instruction = ⟨.bin .cmp .q (.reg reg) (.imm value), compareLength⟩)
    (branchEncoding : branchSite.instruction = ⟨.jcc test.condition jump, branchLength⟩)
    (consecutive : branchSite.offset = compareSite.offset + compareLength)
    (compareFits : compareSite.offset < 2 ^ 64) (branchFits : branchSite.offset < 2 ^ 64)
    (image : ImageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 compareSite.offset)
    (live : s.ms = none)
    (target : canonical (base + BitVec.ofNat 64 (branchSite.offset + branchLength) + jump) = true) :
    ∃ t trace, Prefix base s t 2 trace ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = base + BitVec.ofNat 64 (branchSite.offset + branchLength) +
        (if test.holds (s.regs.get reg).toNat value.toNat then jump else 0) ∧
      DataTrace (fun _ => False) (fun _ => False) trace := by
  let a := sizeCompareImm s reg value compareLength
  let t := tableAt a (base + BitVec.ofNat 64 (branchSite.offset + branchLength) +
    (if test.holds (s.regs.get reg).toNat value.toNat then jump else 0))
  have aPC : a.rip = base + BitVec.ofNat 64 branchSite.offset := by
    change s.rip + BitVec.ofNat 64 compareLength = _
    rw [pc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, consecutive]
  have next : a.rip + BitVec.ofNat 64 branchLength =
      base + BitVec.ofNat 64 (branchSite.offset + branchLength) := by
    rw [aPC, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have canonicalTarget : canonical (a.rip + BitVec.ofNat 64 branchLength + jump) = true := by
    rw [next]
    exact target
  have choose : step branchSite.instruction a = t := by
    rw [branchEncoding, conditionBranch_eval a test.condition jump branchLength live canonicalTarget, next]
    have tested : test.condition.eval a.flags = test.holds (s.regs.get reg).toNat value.toNat :=
      condition_holds test s reg value compareLength
    rw [tested]
    cases flag : test.holds (s.regs.get reg).toNat value.toNat <;> simp [t, flag]
  have p0 := prefix_endpoint (s := s) (m := a) (site := compareSite) hasCompare image pc compareFits live live
    (by rw [compareEncoding]; exact compareImm_eval s reg value compareLength live)
    (by rw [compareEncoding]; intro bad; cases bad)
  have p1 := prefix_endpoint (s := a) (m := t) (site := branchSite) hasBranch image aPC branchFits live live
    choose (by rw [branchEncoding]; intro bad; cases bad)
  refine ⟨t, _, p0.append p1, live, rfl, rfl, rfl, ?_⟩
  apply DataTrace.append
  · apply DataTrace.observation
    unfold Site.dataAccesses
    rw [compareEncoding]
    exact DataTrace.empty _ _
  · apply DataTrace.observation
    unfold Site.dataAccesses
    rw [branchEncoding]
    exact DataTrace.empty _ _

theorem threshold_step {s : Cpu} {base : Val} (test : Threshold) (reg : GPR) (value jump : Val)
    (compareSite branchSite : Site) (compareLength branchLength : Nat)
    (hasCompare : siteAt compareSite.offset = some compareSite)
    (hasBranch : siteAt branchSite.offset = some branchSite)
    (compareEncoding : compareSite.instruction = ⟨.bin .cmp .q (.reg reg) (.imm value), compareLength⟩)
    (branchEncoding : branchSite.instruction = ⟨.jcc test.condition jump, branchLength⟩)
    (consecutive : branchSite.offset = compareSite.offset + compareLength)
    (compareFits : compareSite.offset < 2 ^ 64) (branchFits : branchSite.offset < 2 ^ 64)
    (image : ImageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 compareSite.offset)
    (live : s.ms = none)
    (target : canonical (base + BitVec.ofNat 64 (branchSite.offset + branchLength) + jump) = true) :
    ∃ t trace, Prefix base s t 2 trace ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = base + BitVec.ofNat 64 (branchSite.offset + branchLength) +
        (if test.holds (s.regs.get reg).toNat value.toNat then jump else 0) := by
  obtain ⟨t, trace, ran, done, mem, regs, next, _⟩ := threshold_step_observed test reg value jump compareSite branchSite
    compareLength branchLength hasCompare hasBranch compareEncoding branchEncoding consecutive compareFits branchFits
    image pc live target
  exact ⟨t, trace, ran, done, mem, regs, next⟩

end Snappy.CompressBlock.X86_64
