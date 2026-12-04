import SnappyProofs.CompressBlock.X86_64MatchGuard
import SnappyProofs.CompressBlock.X86_64MatchBytes
import SnappyProofs.CompressBlock.X86_64MatchAdvance

namespace Snappy.CompressBlock.X86_64

open X86

def matchSaved (r : Regs) : Regs :=
  ((r.set .rax 0).set .rdx 0).set .r14 0

inductive MatchIteration (base : Val) (s : Cpu) : Cpu → Nat → List Access → Prop where
  | exhausted {t trace} (path : Prefix base s t 2 trace)
      (pc : t.rip = base + 346#64) (live : t.ms = none) (mem : t.mem = s.mem)
      (regs : t.regs = s.regs) (atEnd : s.regs.r9.toNat ≤ s.regs.r14.toNat) :
      MatchIteration base s t 2 trace
  | mismatch {t trace} (path : Prefix base s t 5 trace)
      (pc : t.rip = base + 346#64) (live : t.ms = none) (mem : t.mem = s.mem)
      (saved : matchSaved t.regs = matchSaved s.regs) (earlier : t.regs.rdx = s.regs.rdx)
      (current : t.regs.r14 = s.regs.r14)
      (under : s.regs.r14.toNat < s.regs.r9.toNat)
      (different : sourceByte s s.regs.rdx ≠ sourceByte s s.regs.r14) :
      MatchIteration base s t 5 trace
  | extend {t trace} (path : Prefix base s t 8 trace)
      (pc : t.rip = base + 322#64) (live : t.ms = none) (mem : t.mem = s.mem)
      (saved : matchSaved t.regs = matchSaved s.regs) (earlier : t.regs.rdx = s.regs.rdx + 1)
      (current : t.regs.r14 = s.regs.r14 + 1) (under : s.regs.r14.toNat < s.regs.r9.toNat)
      (same : sourceByte s s.regs.rdx = sourceByte s s.regs.r14) :
      MatchIteration base s t 8 trace

theorem match_iteration {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 322#64) (live : s.ms = none)
    (canonicalExit : canonical (base + 346#64) = true)
    (canonicalGuard : canonical (base + 322#64) = true)
    (earlier : s.regs.rdx.toNat < s.regs.r14.toNat) :
    ∃ t n trace, MatchIteration base s t n trace ∧
      DataTrace (ContainsByte s.regs.r8 s.regs.r9.toNat) (fun _ => False) trace := by
  obtain ⟨a, _, begun, aLive, aMem, aRegs, aPC, guardTrace⟩ := match_guard image pc live canonicalExit
  by_cases under : s.regs.r14.toNat < s.regs.r9.toNat
  · rw [ite_eq_left under] at aPC
    have aImage : ImageLoaded base a.mem := by rwa [aMem]
    obtain ⟨b, _, compared, bLive, bMem, bRegs, bPC, comparisonTrace⟩ := compare_match_bytes aImage aPC aLive canonicalExit
    have bMem' := bMem.trans aMem
    have bEarlier : b.regs.rdx = s.regs.rdx := by
      rw [bRegs]
      change a.regs.rdx = s.regs.rdx
      exact congrArg Regs.rdx aRegs
    have bCurrent : b.regs.r14 = s.regs.r14 := by
      rw [bRegs]
      change a.regs.r14 = s.regs.r14
      exact congrArg Regs.r14 aRegs
    have bSaved : matchSaved b.regs = matchSaved s.regs := by
      rw [bRegs]
      change matchSaved a.regs = matchSaved s.regs
      exact congrArg matchSaved aRegs
    have byteRewrite (r : GPR) :
        sourceByte a (a.regs.get r) = sourceByte s (s.regs.get r) := by
      rw [sourceByte, aRegs, aMem]
      rfl
    change b.rip = base + (if sourceByte a (a.regs.get .rdx) = sourceByte a (a.regs.get .r14)
      then 338#64 else 346#64) at bPC
    rw [byteRewrite .rdx, byteRewrite .r14] at bPC
    rw [aRegs] at comparisonTrace
    have byteSlice {position : Val} {address : Val} (index : position.toNat < s.regs.r9.toNat)
        (touched : ContainsByte (s.regs.r8 + position) 1 address) : ContainsByte s.regs.r8 s.regs.r9.toNat address := by
      apply ContainsByte.shiftInto (start := position.toNat) (size := 1) _ (by omega)
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact touched
    have comparisonGrant := comparisonTrace.weaken
      (fun _ touch => touch.elim (byteSlice (Nat.lt_trans earlier under)) (byteSlice under)) (fun _ bad => bad)
    have guardGrant : DataTrace (ContainsByte s.regs.r8 s.regs.r9.toNat) (fun _ => False) _ :=
      guardTrace.weaken (fun _ bad => bad.elim) (fun _ bad => bad)
    by_cases same : sourceByte s s.regs.rdx = sourceByte s s.regs.r14
    · have equal : sourceByte s (s.regs.get .rdx) = sourceByte s (s.regs.get .r14) := same
      rw [ite_eq_left equal] at bPC
      have bImage : ImageLoaded base b.mem := by rwa [bMem']
      obtain ⟨t, _, advanced, tPC, tMem, tLive, tRegs, stepTrace⟩ := advance_match bImage bPC bLive canonicalGuard
      have tSaved : matchSaved t.regs = matchSaved s.regs := by
        rw [tRegs]
        exact bSaved
      have tEarlier : t.regs.rdx = s.regs.rdx + 1 := by
        rw [tRegs]
        exact congrArg (· + 1) bEarlier
      have tCurrent : t.regs.r14 = s.regs.r14 + 1 := by
        rw [tRegs]
        exact congrArg (· + 1) bCurrent
      exact ⟨t, 8, _, .extend (begun.append (compared.append advanced)) tPC tLive (tMem.trans bMem')
        tSaved tEarlier tCurrent under same, guardGrant.append
          (comparisonGrant.append (stepTrace.weaken (fun _ bad => bad.elim) (fun _ bad => bad)))⟩
    · have mismatch : sourceByte s (s.regs.get .rdx) ≠ sourceByte s (s.regs.get .r14) := same
      rw [ite_eq_right mismatch] at bPC
      exact ⟨b, 5, _, .mismatch (begun.append compared) bPC bLive bMem' bSaved bEarlier bCurrent under same, guardGrant.append comparisonGrant⟩
  · rw [ite_eq_right under] at aPC
    exact ⟨a, 2, _, .exhausted begun aPC aLive aMem aRegs (by omega), guardTrace.weaken (fun _ bad => bad.elim) (fun _ bad => bad)⟩

end Snappy.CompressBlock.X86_64
