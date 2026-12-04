import SnappyProofs.CompressBlock.X86_64EmitGuards

namespace Snappy.CompressBlock.X86_64

open X86

def usesCopyOne (s : Cpu) : Prop := s.regs.rax.toNat < 12 ∧ s.regs.r11.toNat < 2048

instance (s : Cpu) : Decidable (usesCopyOne s) := by unfold usesCopyOne; infer_instance

/-- The linked control flow selects the shortest encoding exactly when
both the copy length and distance fit the type-1 fields. -/
theorem final_copy_mode {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 403#64) (live : s.ms = none)
    (canonicalLong : canonical (base + 457#64) = true) :
    ∃ t trace, Prefix base s t (if s.regs.rax.toNat < 12 then 4 else 2) trace ∧
      t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = (base + if usesCopyOne s then 418#64 else 457#64) ∧ DataTrace (fun _ => False) (fun _ => False) trace := by
  obtain ⟨a, path, checked, aLive, aMem, aRegs, aPC, firstData⟩ := copy_short_length_guard image pc live canonicalLong
  by_cases long : 12 ≤ s.regs.rax.toNat
  · have wide : ¬usesCopyOne s := by
      intro short
      unfold usesCopyOne at short
      omega
    have enough : ¬s.regs.rax.toNat < 12 := by omega
    rw [ite_eq_left long] at aPC
    rw [ite_eq_right enough]
    refine ⟨a, path, checked, aLive, aMem, aRegs, ?_, firstData⟩
    rwa [ite_eq_right wide]
  · have shortLen : s.regs.rax.toNat < 12 := by omega
    rw [ite_eq_right long] at aPC
    have aImage : ImageLoaded base a.mem := by rwa [aMem]
    obtain ⟨t, suffix, checkedOff, tLive, tMem, tRegs, tPC, secondData⟩ := copy_short_distance_guard aImage aPC aLive canonicalLong
    rw [aRegs] at tPC
    rw [ite_eq_left shortLen]
    refine ⟨t, path ++ suffix, checked.append checkedOff, tLive, tMem.trans aMem, tRegs.trans aRegs, ?_, firstData.append secondData⟩
    by_cases fits : s.regs.r11.toNat < 2048
    · have short : usesCopyOne s := ⟨shortLen, fits⟩
      rw [ite_eq_left short]
      have notWide : ¬2048 ≤ s.regs.r11.toNat := by omega
      rwa [ite_eq_right notWide] at tPC
    · have wide : ¬usesCopyOne s := by
        intro short
        exact fits short.2
      rw [ite_eq_right wide]
      have tooFar : 2048 ≤ s.regs.r11.toNat := by omega
      rwa [ite_eq_left tooFar] at tPC

end Snappy.CompressBlock.X86_64
