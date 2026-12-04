import SnappyProofs.CompressBlock.X86_64CopyRemainder
import SnappyProofs.CompressBlock.X86_64CopyLast
import SnappyProofs.CompressBlock.X86_64CopySeries
import SnappyProofs.CompressBlock.X86_64LiteralHeader

namespace Snappy.CompressBlock.X86_64

open X86 EthLib.Networking.Snappy

/-- Complete the linked copy split with the optional 60-byte fragment
and the final shortest element. -/
theorem emit_copy_remainder {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 380#64) (live : s.ms = none)
    (min : 4 ≤ s.regs.rax.toNat) (max : s.regs.rax.toNat < 68)
    (canonicalMode : canonical (base + 403#64) = true)
    (canonicalWide : canonical (base + 457#64) = true) (canonicalDone : canonical (base + 480#64) = true)
    (disjoint : ∀ i < 864, ¬ContainsByte s.regs.r10 6 (base + BitVec.ofNat 64 i)) :
    let bytes := copyRemainderTags s.regs.r11.toNat s.regs.rax.toNat
    ∃ t n trace, Prefix base s t n trace ∧ n ≤ 21 ∧ t.rip = base + 480#64 ∧ t.ms = none ∧
      copySaved t.regs = copySaved s.regs ∧ t.regs.r10 = s.regs.r10 + BitVec.ofNat 64 bytes.length ∧
      WriteSpan s.mem t.mem s.regs.r10 bytes ∧
      DataTrace (fun _ => False) (ContainsByte s.regs.r10 bytes.length) trace ∧
      WrittenSpan trace s.regs.r10 bytes.length := by
  dsimp only
  have first : ∀ i < 864, ¬ContainsByte s.regs.r10 3 (base + BitVec.ofNat 64 i) := by
    intro i hi
    rintro ⟨j, hj, same⟩
    exact disjoint i hi ⟨j, by omega, same⟩
  obtain ⟨a, before, checked, aPC, aLive, aMin, aMax, wrote, firstData, firstCovered⟩ :=
    reduce_copy_remainder image pc live min max canonicalMode (fun _ => first)
  by_cases extra : 64 < s.regs.rax.toNat
  · rw [ite_eq_left extra] at checked wrote firstData firstCovered
    obtain ⟨aMem, aRegs⟩ := wrote
    have width := Nat.not_le_of_gt extra
    rw [copyRemainderTags, ite_eq_right width]
    have preWrite : WriteSpan s.mem a.mem s.regs.r10 (copyTwo s.regs.r11.toNat 60) := by
      rw [aMem]
      exact copyTwoMemory_ref s.mem s.regs.r10 (-18) s.regs.r11 60 (by decide)
    have aImage : ImageLoaded base a.mem := by
      rw [aMem]
      exact image_after_copy2 image first
    have aSafe : ∀ i < 864, ¬ContainsByte a.regs.r10 3 (base + BitVec.ofNat 64 i) := by
      intro i hi
      rw [aRegs]
      change ¬ContainsByte (s.regs.r10 + 3#64) 3 (base + BitVec.ofNat 64 i)
      rintro ⟨j, hj, same⟩
      apply disjoint i hi
      refine ⟨3 + j, by omega, ?_⟩
      change _ = s.regs.r10 + BitVec.ofNat 64 3 + BitVec.ofNat 64 j at same
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at same
      exact same
    obtain ⟨t, n, after, emitted, steps, tPC, tLive, tSaved, tDest, tailWrite, tailData, tailCovered⟩ :=
      emit_copy_element aImage aPC aLive aMin aMax canonicalWide canonicalDone aSafe
    have aLength : a.regs.rax.toNat = s.regs.rax.toNat - 60 := by
      rw [aRegs]
      change (s.regs.rax - 60#64).toNat = _
      rw [BitVec.toNat_sub_of_le]
      · rfl
      · rw [BitVec.le_def]
        change 60 ≤ s.regs.rax.toNat
        omega
    have aDist : a.regs.r11 = s.regs.r11 := by rw [aRegs]; rfl
    have aDest : a.regs.r10 = s.regs.r10 + 3#64 := by rw [aRegs]; rfl
    rw [aLength, aDist, aDest] at tailWrite
    have combined := preWrite.append tailWrite (by
      unfold copyElement
      split <;> simp [copyOne, copyTwo])
    refine ⟨t, 6 + n, before ++ after, checked.append emitted, by omega, tPC, tLive, ?_, ?_, combined, ?_, ?_⟩
    · rw [tSaved, aRegs]
      rfl
    · rw [tDest, aLength, aDist, aDest, List.length_append]
      change s.regs.r10 + BitVec.ofNat 64 3 + BitVec.ofNat 64 _ = _
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      rfl
    · rw [aLength, aDist, aDest] at tailData
      rw [List.length_append]
      change DataTrace _ (ContainsByte s.regs.r10 (3 + _)) _
      exact (firstData.weaken (fun _ bad => bad) (fun _ inside => inside.widen (by omega))).append
        (tailData.weaken (fun _ bad => bad) (fun _ inside => inside.shiftInto (Nat.le_refl _)))
    · rw [aLength, aDist, aDest] at tailCovered
      rw [List.length_append]
      exact firstCovered.append tailCovered
  · rw [ite_eq_right extra] at checked wrote firstData firstCovered
    obtain ⟨aMem, aRegs⟩ := wrote
    have width : s.regs.rax.toNat ≤ 64 := by omega
    rw [copyRemainderTags, ite_eq_left width]
    have aImage : ImageLoaded base a.mem := by rwa [aMem]
    have aSafe : ∀ i < 864, ¬ContainsByte a.regs.r10 3 (base + BitVec.ofNat 64 i) := by rwa [aRegs]
    obtain ⟨t, n, after, emitted, steps, tPC, tLive, tSaved, tDest, written, tailData, tailCovered⟩ :=
      emit_copy_element aImage aPC aLive aMin aMax canonicalWide canonicalDone aSafe
    rw [aMem, aRegs] at written
    rw [aRegs] at tSaved tDest
    rw [aRegs] at tailData tailCovered
    exact ⟨t, 2 + n, before ++ after, checked.append emitted, by omega, tPC, tLive, tSaved, tDest, written,
      (firstData.weaken (fun _ bad => bad) (fun _ inside => False.elim (by obtain ⟨i, hi, _⟩ := inside; omega))).append
        tailData, tailCovered.prepend⟩

end Snappy.CompressBlock.X86_64
