import SnappyProofs.CompressBlock.X86_64CompareWidth

namespace Snappy.CompressBlock.X86_64

open X86

theorem readN_fits (m : Mem) (address : Val) (count : Nat) :
    (m.readN address count).toNat < 2 ^ (8 * count) := by
  induction count generalizing address with
  | zero => simp [Mem.readN]
  | succ n ih =>
    simp only [Mem.readN, BitVec.toNat_or, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
    apply Nat.or_lt_two_pow
    · have smaller := ih (address + 1)
      have shifted : (m.readN (address + 1) n).toNat <<< 8 < 2 ^ (8 * (n + 1)) := by
        rw [Nat.shiftLeft_eq, Nat.mul_add, Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_right smaller (by decide)
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) shifted
    · exact Nat.lt_of_lt_of_le (BitVec.isLt (m.read address)) (Nat.pow_le_pow_right (by decide) (by omega))

theorem sourceWord_dword (s : Cpu) (index : GPR) :
    Value.trunc .d (sourceWord s .d index) = sourceWord s .d index := by
  apply BitVec.eq_of_toNat_eq
  rw [truncateNat, Nat.mod_eq_of_lt]
  exact readN_fits s.mem (s.regs.r8 + s.regs.get index) 4

theorem sourceWord_dwordFit (s : Cpu) (index : GPR) : (sourceWord s .d index).toNat < 2 ^ 32 :=
  readN_fits s.mem (s.regs.r8 + s.regs.get index) 4

/-- The two fetched source reads compare the complete four-byte
sequences at the current scan position and the saved candidate. -/
theorem compare_probe_words_observed {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 180#64) (live : s.ms = none)
    (canonicalLoop : canonical (base + 129#64) = true) :
    ∃ t trace, Prefix base s t 3 trace ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = s.regs.set .rax (sourceWord s .d .r14) ∧
      t.rip = (base + if sourceWord s .d .r14 = sourceWord s .d .rdi then 190#64 else 129#64) ∧
      DataTrace (fun loc => ContainsByte (s.regs.r8 + s.regs.r14) 4 loc ∨
        ContainsByte (s.regs.r8 + s.regs.rdi) 4 loc) (fun _ => False) trace := by
  let loadSite : Site := ⟨180, [0x43, 0x8b, 0x04, 0x30], loadSourceWord .r14⟩
  let cmpSite : Site := ⟨184, [0x41, 0x3b, 0x04, 0x38], compareSource .d .rdi⟩
  let branchSite : Site := ⟨188, [0x75, 0xc3], ⟨.jcc .ne (-61), 2⟩⟩
  let a := sourceLoaded s (sourceWord s .d .r14) 4
  let b := sourceCompared a .d .rdi
  let t := tableAt b (base + if sourceWord s .d .r14 = sourceWord s .d .rdi then 190#64 else 129#64)
  have i0 : siteAt loadSite.offset = some loadSite := by decide +kernel
  have i1 : siteAt cmpSite.offset = some cmpSite := by decide +kernel
  have i2 : siteAt branchSite.offset = some branchSite := by decide +kernel
  have aPC : a.rip = base + 184#64 := by change s.rip + 4#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have bPC : b.rip = base + 188#64 := by change a.rip + 4#64 = _; rw [aPC, BitVec.add_assoc]; rfl
  have target : b.rip + 2#64 + (-61 : Val) = base + 129#64 := by
    rw [bPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have canonicalTarget : canonical (b.rip + 2#64 + (-61 : Val)) = true := by
    rw [target]
    exact canonicalLoop
  have sameRegs : a.regs = s.regs.set .rax (sourceWord s .d .r14) := by
    change s.regs.set .rax (Value.trunc .d (sourceWord s .d .r14)) = _
    rw [sourceWord_dword]
  have left : Value.trunc .d a.regs.rax = sourceWord s .d .r14 := by
    rw [sameRegs]
    exact sourceWord_dword s .r14
  have right : Value.trunc .d (sourceWord a .d .rdi) = sourceWord s .d .rdi := sourceWord_dword s .rdi
  have same : b.flags.zf = decide (sourceWord s .d .r14 = sourceWord s .d .rdi) := by
    change (sourceCompared a .d .rdi).flags.zf = _
    rw [sourceCompared_zf, left, right]
  have branch : step branchSite.instruction b = t := by
    change step ⟨.jcc .ne (-61), 2⟩ b = _
    rw [mismatch_eval b (-61) live canonicalTarget, same, target, bPC]
    by_cases eq : sourceWord s .d .r14 = sourceWord s .d .rdi <;> simp [t, eq, BitVec.add_assoc]
  have p0 := prefix_endpoint (s := s) (m := a) (site := loadSite) i0 image pc (by decide)
    live live (loadSourceWord_eval s .r14 live) (by intro bad; cases bad)
  have p1 := prefix_endpoint (s := a) (m := b) (site := cmpSite) i1 image aPC (by decide)
    live live (compareSource_eval a .d .rdi live) (by intro bad; cases bad)
  have p2 := prefix_endpoint (s := b) (m := t) (site := branchSite) i2 image bPC (by decide)
    live live branch (by intro bad; cases bad)
  refine ⟨t, _, p0.append (p1.append p2), live, rfl, sameRegs, rfl, ?_⟩
  have current := loadSourceWord_observed (site := loadSite) (s := s) (t := a) .r14 rfl
  have prior := compareSource_observed (site := cmpSite) (s := a) (t := b) .d .rdi rfl
  change DataTrace (ContainsByte (s.regs.r8 + s.regs.rdi) 4) (fun _ => False) _ at prior
  exact (current.weaken (fun _ touch => .inl touch) (fun _ bad => bad)).append
    ((prior.weaken (fun _ touch => .inr touch) (fun _ bad => bad)).append
      (DataTrace.observation (DataTrace.empty _ _)))

theorem compare_probe_words {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 180#64) (live : s.ms = none)
    (canonicalLoop : canonical (base + 129#64) = true) :
    ∃ t trace, Prefix base s t 3 trace ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = s.regs.set .rax (sourceWord s .d .r14) ∧
      t.rip = base + if sourceWord s .d .r14 = sourceWord s .d .rdi then 190#64 else 129#64 := by
  obtain ⟨t, trace, ran, alive, memory, regs, endPC, _⟩ := compare_probe_words_observed image pc live canonicalLoop
  exact ⟨t, trace, ran, alive, memory, regs, endPC⟩

end Snappy.CompressBlock.X86_64
