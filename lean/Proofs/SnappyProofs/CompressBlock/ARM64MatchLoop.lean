import SnappyProofs.CompressBlock.ARM64MatchExtend

namespace Snappy.CompressBlock.ARM64

open Arm64

private theorem sameReg {s t : State} (regs : t.regs = s.regs) (i : BitVec 5) :
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  simp only [State.readReg64, regs]

private theorem reg_of_nat (x : Addr) : BitVec.ofNat 64 x.toNat = x := BitVec.ofNat_toNat 64 x

private theorem advance_index (x : Addr) {max : Addr} (under : x.toNat < max.toNat) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add]
  have bound := max.isLt
  change (x.toNat + 1) % 2 ^ 64 = x.toNat + 1
  omega

/-- The complete linked byte extension finds the longest successor run
that matches the candidate, within the original source length. -/
theorem extension_loop {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 300#64)
    (prior : (s.readReg64 .x16).toNat < (s.readReg64 .x10).toNat)
    (within : (s.readReg64 .x10).toNat ≤ (s.readReg64 .x4).toNat)
    (readable : ∀ i < (s.readReg64 .x4).toNat,
      s.mem.canRead (s.readReg64 .x3 + BitVec.ofNat 64 i) 1 = true) :
    ∃ st extra, Within base s st (9 * ((s.readReg64 .x4).toNat - (s.readReg64 .x10).toNat) + 6) ∧ st.pc = base + 336#64 ∧
      st.mem = s.mem ∧ st.status = .Running ∧
      (st.readReg64 .x10).toNat = (s.readReg64 .x10).toNat + extra ∧
      (st.readReg64 .x16).toNat = (s.readReg64 .x16).toNat + extra ∧
      (st.readReg64 .x10).toNat ≤ (s.readReg64 .x4).toNat ∧
      MatchFrame s st ∧
      (∀ j < extra,
        s.mem.read8 (s.readReg64 .x3 + BitVec.ofNat 64 ((s.readReg64 .x10).toNat + j)) =
        s.mem.read8 (s.readReg64 .x3 + BitVec.ofNat 64 ((s.readReg64 .x16).toNat + j))) ∧
      ((st.readReg64 .x10).toNat = (s.readReg64 .x4).toNat ∨
        s.mem.read8 (s.readReg64 .x3 + st.readReg64 .x10) ≠
        s.mem.read8 (s.readReg64 .x3 + st.readReg64 .x16)) := by
  generalize size : (s.readReg64 .x4).toNat - (s.readReg64 .x10).toNat = remaining
  induction remaining using Nat.strongRecOn generalizing s with
  | _ remaining ih =>
    obtain ⟨guarded, beginRun, memG, liveG, regsG, pcG⟩ :=
      extension_end_guard loaded running pc
    have srcG : guarded.readReg64 .x3 = s.readReg64 .x3 := sameReg regsG _
    have limitG : guarded.readReg64 .x4 = s.readReg64 .x4 := sameReg regsG _
    have curG : guarded.readReg64 .x10 = s.readReg64 .x10 := sameReg regsG _
    have prevG : guarded.readReg64 .x16 = s.readReg64 .x16 := sameReg regsG _
    by_cases ended : (s.readReg64 .x4).toNat ≤ (s.readReg64 .x10).toNat
    · rw [ite_eq_left ended] at pcG
      refine ⟨guarded, 0, beginRun.within.weaken (by omega), pcG, memG, liveG, ?_, ?_, ?_, MatchFrame.ofRegisters regsG, ?_, Or.inl ?_⟩
      · rw [curG, Nat.add_zero]
      · rw [prevG, Nat.add_zero]
      · rwa [curG]
      · omega
      · rw [curG]
        omega
    · rw [ite_eq_right ended] at pcG
      have under : (s.readReg64 .x10).toNat < (s.readReg64 .x4).toNat := by omega
      have guardedImage : HasImage base guarded.mem := by rwa [memG]
      have previousReadable : guarded.mem.canRead (previousAddress guarded) 1 = true := by
        rw [previousAddress, memG, srcG, prevG, ← reg_of_nat (s.readReg64 .x16)]
        exact readable _ (by omega)
      have currentReadable : guarded.mem.canRead (currentAddress guarded) 1 = true := by
        rw [currentAddress, memG, srcG, curG, ← reg_of_nat (s.readReg64 .x10)]
        exact readable _ under
      obtain ⟨checked, readRun, memB, liveB, srcB, limitB, prevB, curB, frameB, pcB⟩ :=
        extension_bytes guardedImage liveG pcG previousReadable currentReadable
      have readBits : checked.pc = (if s.mem.read8 (s.readReg64 .x3 + s.readReg64 .x16) =
          s.mem.read8 (s.readReg64 .x3 + s.readReg64 .x10) then base + 324#64 else base + 336#64) := by
        rw [pcB, memG, previousAddress, currentAddress, srcG, curG, prevG]
      by_cases equal : s.mem.read8 (s.readReg64 .x3 + s.readReg64 .x16) =
          s.mem.read8 (s.readReg64 .x3 + s.readReg64 .x10)
      · rw [ite_eq_left equal] at readBits
        have memB' := memB.trans memG
        have checkedImage : HasImage base checked.mem := by rwa [memB']
        obtain ⟨stepped, moved, pcS, memC, liveC, srcC, limitC, prevC, curC, frameC⟩ :=
          extension_advance checkedImage liveB readBits
        have srcEq := srcC.trans (srcB.trans srcG)
        have limitEq := limitC.trans (limitB.trans limitG)
        have memEq := memC.trans memB'
        have stepCur : (stepped.readReg64 .x10).toNat = (s.readReg64 .x10).toNat + 1 := by
          rw [curC, curB, curG, advance_index _ under]
        have stepPrev : (stepped.readReg64 .x16).toNat = (s.readReg64 .x16).toNat + 1 := by
          rw [prevC, prevB, prevG, advance_index _ (Nat.lt_trans prior under)]
        have image : HasImage base stepped.mem := by rwa [memEq]
        have grant : ∀ i < (stepped.readReg64 .x4).toNat,
            stepped.mem.canRead (stepped.readReg64 .x3 + BitVec.ofNat 64 i) 1 = true := by
          rw [limitEq, memEq, srcEq]
          exact readable
        let fuel := (stepped.readReg64 .x4).toNat - (stepped.readReg64 .x10).toNat
        have less : fuel < remaining := by dsimp only [fuel]; rw [limitEq, stepCur]; omega
        have advancePrior : (stepped.readReg64 .x16).toNat < (stepped.readReg64 .x10).toNat := by
          rw [stepCur, stepPrev]
          omega
        have advanceWithin : (stepped.readReg64 .x10).toNat ≤ (stepped.readReg64 .x4).toNat := by
          rw [stepCur, limitEq]
          omega
        obtain ⟨final, extra, rest, finalPC, finalMem, finalLive, finalCur, finalPrev, finalWithin,
          frameF, verified, maximal⟩ :=
          ih fuel less image liveC pcS advancePrior advanceWithin grant rfl
        rw [limitEq] at finalWithin
        refine ⟨final, extra + 1, ((beginRun.append (readRun.append moved)).within.append rest).weaken (by omega),
          finalPC, finalMem.trans memEq, finalLive, ?_, ?_, finalWithin,
          (((MatchFrame.ofRegisters regsG).trans frameB).trans frameC).trans frameF, ?_, ?_⟩
        · rw [finalCur, stepCur]
          omega
        · rw [finalPrev, stepPrev]
          omega
        · intro j hj
          cases j with
          | zero =>
            rw [Nat.add_zero, Nat.add_zero, reg_of_nat, reg_of_nat]
            exact equal.symm
          | succ j =>
            have h := verified j (by omega)
            rw [memEq, srcEq, stepCur, stepPrev] at h
            simpa only [Nat.add_assoc, Nat.add_comm 1 j] using h
        · simpa only [limitEq, memEq, srcEq] using maximal
      · rw [ite_eq_right equal] at readBits
        refine ⟨checked, 0, (beginRun.append readRun).within.weaken (by omega), readBits, memB.trans memG, liveB,
          ?_, ?_, ?_, (MatchFrame.ofRegisters regsG).trans frameB, ?_, Or.inr ?_⟩
        · rw [curB, curG, Nat.add_zero]
        · rw [prevB, prevG, Nat.add_zero]
        · rwa [curB, curG]
        · omega
        · rw [curB, curG, prevB, prevG]
          exact fun bad => equal bad.symm

end Snappy.CompressBlock.ARM64
