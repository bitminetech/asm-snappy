import SnappyProofs.CompressBlock.X86_64ProbeStep

namespace Snappy.CompressBlock.X86_64

open X86

inductive ScanResult (base : Val) (level : Nat) (s t : Cpu) : Prop where
  | exhausted (pc : t.rip = base + 570#64) : ScanResult base level s t
  | found (pc : t.rip = base + 190#64)
      (pending : s.regs.r13.toNat < t.regs.r14.toNat)
      (precedes : t.regs.rdi.toNat < t.regs.r14.toNat)
      (inside : t.regs.r14.toNat + 4 ≤ s.regs.r9.toNat)
      (equal : sourceDword t.mem s.regs.r8 t.regs.r14 = sourceDword t.mem s.regs.r8 t.regs.rdi)
      (prior : PriorTable t.mem s.regs.rsi (tableCapacity level) (t.regs.r14.toNat + 1)) :
      ScanResult base level s t

private theorem savedSource {s t : Cpu} (regs : probeSaved t.regs = probeSaved s.regs) : t.regs.r8 = s.regs.r8 := by
  change (probeSaved t.regs).r8 = (probeSaved s.regs).r8
  exact congrArg Regs.r8 regs

private theorem savedLength {s t : Cpu} (regs : probeSaved t.regs = probeSaved s.regs) : t.regs.r9 = s.regs.r9 := by
  change (probeSaved t.regs).r9 = (probeSaved s.regs).r9
  exact congrArg Regs.r9 regs

private theorem savedTable {s t : Cpu} (regs : probeSaved t.regs = probeSaved s.regs) : t.regs.rsi = s.regs.rsi := by
  change (probeSaved t.regs).rsi = (probeSaved s.regs).rsi
  exact congrArg Regs.rsi regs

private theorem savedPending {s t : Cpu} (regs : probeSaved t.regs = probeSaved s.regs) : t.regs.r13 = s.regs.r13 := by
  change (probeSaved t.regs).r13 = (probeSaved s.regs).r13
  exact congrArg Regs.r13 regs

/-- The checked x86-64 scan progresses to an in-range four-byte match
or retires through the tail branch, with only scratch table writes. -/
theorem search_probe_loop {s : Cpu} {base : Val} {level : Nat}
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = base + 129#64)
    (levelFits : level ≤ 6) (inv : ProbeState s level)
    (tableCode : TableCodeSeparate base s.regs.rsi (tableCapacity level))
    (canonicalTail : canonical (base + 570#64) = true)
    (canonicalLoop : canonical (base + 129#64) = true) :
    ∃ t n trace, Prefix base s t n trace ∧ n ≤ 16 * (s.regs.r9.toNat - s.regs.rbp.toNat + 1) ∧
      t.ms = none ∧ ImageLoaded base t.mem ∧ probeSaved t.regs = probeSaved s.regs ∧
      OutsideTableFrame s.regs.rsi (tableCapacity level) s.mem t.mem ∧ ScanResult base level s t ∧ DataTrace (ProbeReads s level) (ProbeWrites s level) trace := by
  generalize measure : s.regs.r9.toNat - s.regs.rbp.toNat = fuel
  induction fuel using Nat.strongRecOn generalizing s with
  | _ fuel ih =>
    obtain ⟨a, _, first, path, aLive, aImage, aSaved, aFrame, outcome, firstTrace⟩ :=
      search_iteration image live pc levelFits inv tableCode canonicalTail canonicalLoop
    cases outcome with
    | exhausted aPC =>
      exact ⟨a, 7, first, path, by omega, aLive, aImage, aSaved, aFrame, .exhausted aPC, firstTrace⟩
    | found aPC pending prior inside equal table =>
      exact ⟨a, 16, first, path, by omega, aLive, aImage, aSaved, aFrame, .found aPC pending prior inside equal table, firstTrace⟩
    | advance aPC aState aProgress =>
      have less : a.regs.r9.toNat - a.regs.rbp.toNat < fuel := by
        rw [savedLength aSaved]
        have inside := aState.cursor
        rw [savedLength aSaved] at inside
        omega
      have aCode : TableCodeSeparate base a.regs.rsi (tableCapacity level) := by rwa [savedTable aSaved]
      obtain ⟨t, beyond, second, rest, cost, tLive, tImage, tSaved, tFrame, result, secondTrace⟩ :=
        ih _ less aImage aLive aPC aState aCode rfl
      rw [savedTable aSaved] at tFrame
      refine ⟨t, 16 + beyond, first ++ second, path.append rest, ?_, tLive, tImage,
        tSaved.trans aSaved, aFrame.trans tFrame, ?_, ?_⟩
      · omega
      · cases result with
        | exhausted tPC => exact .exhausted tPC
        | found tPC pending prior inside equal table =>
          rw [savedPending aSaved] at pending
          rw [savedLength aSaved] at inside
          rw [savedSource aSaved] at equal
          rw [savedTable aSaved] at table
          exact .found tPC pending prior inside equal table
      · unfold ProbeReads ProbeWrites at secondTrace
        rw [savedSource aSaved, savedLength aSaved, savedTable aSaved] at secondTrace
        exact firstTrace.append secondTrace

end Snappy.CompressBlock.X86_64
