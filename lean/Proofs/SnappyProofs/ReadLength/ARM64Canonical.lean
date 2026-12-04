import SnappyProofs.ReadLength.ARM64
import SnappyProofs.ReadLength.ARM64Contract

namespace Snappy.ReadLength.ARM64
open Arm64 SnappyProofs

private theorem Retirement.same {base : Addr} {a b : Event} {s x y : State}
    (left : Retirement base a s x) (right : Retirement base b s y) : a = b ∧ x = y := by
  obtain ⟨i, l, lp, lf, _, rfl, rfl⟩ := left.instruction
  obtain ⟨j, r, rp, rf, _, rfl, rfl⟩ := right.instruction
  have samePC := lp.symm.trans rp
  have off : BitVec.ofNat 64 (4 * i.val) = BitVec.ofNat 64 (4 * j.val) :=
    (BitVec.add_right_inj base).mp samePC
  have bounds : i.val < 24 ∧ j.val < 24 := ⟨i.isLt, j.isLt⟩
  have eq := congrArg BitVec.toNat off
  simp only [BitVec.toNat_ofNat] at eq
  rw [Nat.mod_eq_of_lt (by omega : 4 * i.val < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * j.val < 2 ^ 64)] at eq
  have indexEq : i.val = j.val := by omega
  rw [lf] at rf
  exact ⟨by rw [indexEq], by rw [Option.some.inj rf]⟩

private theorem Retirement.notOutside {base : Addr} {event : Event} {s t : State}
    (retired : Retirement base event s t) : ¬ Outside base s.pc := by
  obtain ⟨i, _, pc, _⟩ := retired.instruction
  exact fun outside => outside i pc

private theorem Path.unique {base : Addr} {s x y : State} {a b : List Event}
    (head : Path base a s x) (tail : Path base b s y)
    (outsideX : Outside base x.pc) (outsideY : Outside base y.pc) :
    a = b ∧ x = y := by
  induction head generalizing b y with
  | refl =>
    cases tail with
    | refl => exact ⟨rfl, rfl⟩
    | step first _ => exact False.elim (first.notOutside outsideX)
  | step first _ ih =>
    cases tail with
    | refl => exact False.elim (first.notOutside outsideY)
    | step second rest =>
      obtain ⟨rfl, rfl⟩ := first.same second
      obtain ⟨rfl, rfl⟩ := ih rest outsideX outsideY
      exact ⟨rfl, rfl⟩

private theorem offsetNat {r : Region} {i : Nat} (valid : r.valid) (fits : i < r.size) :
    (r.base + BitVec.ofNat 64 i).toNat = r.base.toNat + i := by
  unfold Region.valid at valid
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]

private theorem disjointByte {out code : Region} (ov : out.valid) (cv : code.valid)
    (apart : out.disjoint code) {i j : Nat} (hi : i < code.size) (hj : j < out.size) :
    code.base + BitVec.ofNat 64 i ≠ out.base + BitVec.ofNat 64 j := by
  intro eq
  have same := congrArg BitVec.toNat eq
  rw [offsetNat cv hi, offsetNat ov hj] at same
  unfold Region.disjoint at apart
  omega

private theorem codeApart {p : Placement} (ov : p.output.valid) (cv : p.code.valid)
    (apart : p.output.disjoint p.code) (out : 16 ≤ p.output.size) :
    outputAwayFromCode p.codeBase p.output.base := by
  intro i j k
  have hi : i.val < 24 := i.isLt
  have hj : j.val < 4 := j.isLt
  have hk : k.val < 8 := k.isLt
  have wordByte : 4 * i.val + j.val < p.code.size := by change 4 * i.val + j.val < 96; omega
  have second : 8 + k.val < p.output.size := by omega
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ⟨disjointByte ov cv apart wordByte (by omega), disjointByte ov cv apart wordByte second⟩

theorem callWitness {start : CallState} (entry : callEntry start) :
    ∃ final, callRuns start final (expectedTrace start).length (expectedTrace start) ∧
      callReference start final := by
  obtain ⟨code, _, _, output, _, _, outSize, apart, _, _, _, _, _, pc, running, _,
    loaded, src, dst, address, count, desc0, desc1, able0, able1, readable⟩ := entry
  have desc0' : start.cpu.mem.canRead (start.cpu.readReg64 .x0) 8 = true := src.symm ▸ desc0
  have desc1' : start.cpu.mem.canRead (start.cpu.readReg64 .x0 + 8#64) 8 = true := src.symm ▸ desc1
  have count' : (start.cpu.mem.read64 (start.cpu.readReg64 .x0 + 8#64)).toNat =
      start.call.bytes.length := src.symm ▸ count
  have readable' : ∀ j b, start.call.bytes[j]? = some b →
      let a := start.cpu.mem.read64 (start.cpu.readReg64 .x0) + BitVec.ofNat 64 j
      start.cpu.mem.canRead a 1 = true ∧ start.cpu.mem.read8 a = b.toBitVec := by
    intro j b indexed
    simp only [src, address]
    exact readable j b indexed
  have able0' : start.cpu.mem.canWrite (start.cpu.readReg64 .x1) 8 = true := dst.symm ▸ able0
  have able1' : start.cpu.mem.canWrite (start.cpu.readReg64 .x1 + 8#64) 8 = true := dst.symm ▸ able1
  have separated : outputAwayFromCode start.call.codeBase (start.cpu.readReg64 .x1) :=
    dst.symm ▸ codeApart output code apart outSize
  obtain ⟨final, path, finished, _, returned, reference⟩ :=
    arm64_result start.call.bytes loaded running pc desc0' desc1' count' readable' able0' able1' separated
  rw [src, address, dst] at path
  refine ⟨⟨start.call, final⟩, ⟨rfl, rfl, finished, returned, path⟩, ?_⟩
  unfold callReference
  cases result : SnappyReference.readLength start.call.bytes with
  | none => simpa only [result] using reference
  | some pair =>
    obtain ⟨n, used⟩ := pair
    simpa only [result, dst] using reference

theorem callCanonical {start finish : CallState} {n : Nat} {events : List Event}
    (entry : callEntry start) (ran : callRuns start finish n events) :
    (expectedTrace start).length = n ∧ events = expectedTrace start ∧ callReference start finish := by
  obtain ⟨canonical, normal, reference⟩ := callWitness entry
  have outside : Outside start.call.codeBase (start.cpu.readReg64 .lr) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, excluded, _⟩ := entry
    exact excluded
  obtain ⟨finishLayout, length, _, returns, path⟩ := ran
  obtain ⟨canonicalLayout, _, _, cReturns, cPath⟩ := normal
  obtain ⟨rfl, same⟩ := Path.unique cPath path (cReturns.symm ▸ outside) (returns.symm ▸ outside)
  have ident : canonical = finish := by
    cases canonical
    cases finish
    simp only [CallState.mk.injEq]
    exact ⟨canonicalLayout.trans finishLayout.symm, same⟩
  exact ⟨length, rfl, ident ▸ reference⟩
end Snappy.ReadLength.ARM64
