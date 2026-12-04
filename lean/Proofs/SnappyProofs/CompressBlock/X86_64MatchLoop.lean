import SnappyProofs.CompressBlock.X86_64MatchIteration

namespace Snappy.CompressBlock.X86_64

open X86

private theorem savedInput {s t : Cpu} (saved : matchSaved t.regs = matchSaved s.regs) :
    t.regs.r8 = s.regs.r8 := by
  change (matchSaved t.regs).r8 = (matchSaved s.regs).r8
  exact congrArg Regs.r8 saved

private theorem savedLength {s t : Cpu} (saved : matchSaved t.regs = matchSaved s.regs) :
    t.regs.r9 = s.regs.r9 := by
  change (matchSaved t.regs).r9 = (matchSaved s.regs).r9
  exact congrArg Regs.r9 saved

private theorem incrementNat (a : Val) {finish : Val} (inside : a.toNat < finish.toNat) :
    (a + 1).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add]
  have max := finish.isLt
  change (a.toNat + 1) % (2 ^ 64) = _
  rw [Nat.mod_eq_of_lt (by omega)]

/-- The linked extension finds the maximal equal byte run within the
source. The exact trace includes two guard steps on exhaustion or five
steps on a mismatch, in addition to eight steps per matched byte. -/
theorem extend_match {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 322#64) (live : s.ms = none)
    (canonicalExit : canonical (base + 346#64) = true)
    (canonicalGuard : canonical (base + 322#64) = true)
    (earlier : s.regs.rdx.toNat < s.regs.r14.toNat) (within : s.regs.r14.toNat ≤ s.regs.r9.toNat) :
    ∃ t extra trace,
      Prefix base s t (8 * extra + if t.regs.r14 = s.regs.r9 then 2 else 5) trace ∧
      t.rip = base + 346#64 ∧ t.mem = s.mem ∧ t.ms = none ∧
      matchSaved t.regs = matchSaved s.regs ∧
      t.regs.r14.toNat = s.regs.r14.toNat + extra ∧
      t.regs.rdx.toNat = s.regs.rdx.toNat + extra ∧
      t.regs.r14.toNat ≤ s.regs.r9.toNat ∧
      (∀ i < extra, sourceByte s (BitVec.ofNat 64 (s.regs.rdx.toNat + i)) =
        sourceByte s (BitVec.ofNat 64 (s.regs.r14.toNat + i))) ∧
      (t.regs.r14 = s.regs.r9 ∨ sourceByte s t.regs.rdx ≠ sourceByte s t.regs.r14) ∧
      DataTrace (ContainsByte s.regs.r8 s.regs.r9.toNat) (fun _ => False) trace := by
  generalize fuel : s.regs.r9.toNat - s.regs.r14.toNat = remaining
  induction remaining using Nat.strongRecOn generalizing s with
  | _ remaining ih =>
    obtain ⟨a, _, _, phase, firstData⟩ := match_iteration image pc live canonicalExit canonicalGuard earlier
    cases phase with
    | exhausted path aPC aLive aMem aRegs atEnd =>
      rename_i firstTrace
      have finish : a.regs.r14 = s.regs.r9 := by
        rw [aRegs]
        apply BitVec.eq_of_toNat_eq
        omega
      refine ⟨a, 0, firstTrace, ?_, aPC, aMem, aLive, congrArg matchSaved aRegs, ?_, ?_, ?_, ?_, Or.inl finish, firstData⟩
      · simpa only [Nat.mul_zero, Nat.zero_add, finish, ite_true] using path
      · rw [aRegs, Nat.add_zero]
      · rw [aRegs, Nat.add_zero]
      · rwa [aRegs]
      · intro i hi
        omega
    | mismatch path aPC aLive aMem aSaved aEarlier aCurrent under different =>
      rename_i firstTrace
      have notEnded : a.regs.r14 ≠ s.regs.r9 := by
        intro finish
        have equal := congrArg BitVec.toNat (aCurrent.symm.trans finish)
        omega
      refine ⟨a, 0, firstTrace, ?_, aPC, aMem, aLive, aSaved, ?_, ?_, ?_, ?_, Or.inr ?_, firstData⟩
      · simpa only [Nat.mul_zero, Nat.zero_add, ite_eq_right notEnded] using path
      · rw [aCurrent, Nat.add_zero]
      · rw [aEarlier, Nat.add_zero]
      · rwa [aCurrent]
      · intro i hi
        omega
      · rwa [aEarlier, aCurrent]
    | extend path aPC aLive aMem aSaved aEarlier aCurrent under same =>
      rename_i firstTrace
      have srclen := savedLength aSaved
      have srcoff := savedInput aSaved
      have stepEarlier : a.regs.rdx.toNat = s.regs.rdx.toNat + 1 := by
        rw [aEarlier, incrementNat _ (Nat.lt_trans earlier under)]
      have stepCurrent : a.regs.r14.toNat = s.regs.r14.toNat + 1 := by
        rw [aCurrent, incrementNat _ under]
      have less : a.regs.r9.toNat - a.regs.r14.toNat < remaining := by
        rw [srclen, stepCurrent]
        omega
      have aImage : ImageLoaded base a.mem := by rwa [aMem]
      have aEarlier : a.regs.rdx.toNat < a.regs.r14.toNat := by rw [stepEarlier, stepCurrent]; omega
      have aWithin : a.regs.r14.toNat ≤ a.regs.r9.toNat := by rw [srclen, stepCurrent]; omega
      obtain ⟨t, extra, laterTrace, rest, tPC, tMem, tLive, tSaved, tCurrent, tEarlier, tWithin, equal, maximal, restData⟩ :=
        ih _ less aImage aPC aLive aEarlier aWithin rfl
      refine ⟨t, extra + 1, firstTrace ++ laterTrace, ?_, tPC, tMem.trans aMem, tLive, tSaved.trans aSaved, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [srclen] at rest
        have joined := path.append rest
        rw [show 8 * (extra + 1) + (if t.regs.r14 = s.regs.r9 then 2 else 5) =
          8 + (8 * extra + (if t.regs.r14 = s.regs.r9 then 2 else 5)) by omega]
        exact joined
      · rw [tCurrent, stepCurrent]
        omega
      · rw [tEarlier, stepEarlier]
        omega
      · rwa [srclen] at tWithin
      · intro i hi
        cases i with
        | zero => simpa only [Nat.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq] using same
        | succ i =>
          have agrees := equal i (by omega)
          simp only [sourceByte, aMem, srcoff, stepEarlier, stepCurrent] at agrees ⊢
          simpa only [Nat.add_assoc, Nat.add_comm 1 i] using agrees
      · rw [srclen] at maximal
        simpa only [sourceByte, aMem, srcoff] using maximal
      · rw [srcoff, srclen] at restData
        exact firstData.append restData

end Snappy.CompressBlock.X86_64
