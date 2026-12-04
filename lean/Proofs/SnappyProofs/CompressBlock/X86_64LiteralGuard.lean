import SnappyProofs.CompressBlock.X86_64Threshold

namespace Snappy.CompressBlock.X86_64

open X86

def LiteralGuardSites (offset : Nat) : List Site :=
  [⟨offset, [0x48, 0x83, 0xf8, 0x3c], ⟨.bin .cmp .q (.reg .rax) (.imm 60), 4⟩⟩,
   ⟨offset + 4, [0x73, 0x0f], ⟨.jcc .ae 15, 2⟩⟩,
   ⟨offset + 21, [0x48, 0x3d, 0, 1, 0, 0], ⟨.bin .cmp .q (.reg .rax) (.imm 256), 6⟩⟩,
   ⟨offset + 27, [0x73, 0x0e], ⟨.jcc .ae 14, 2⟩⟩]

def literalGuardKnown (offset : Nat) : Prop := offset = 199 ∨ offset = 591 ∨ offset = 728

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem literalGuardSites_exact {offset : Nat} (known : literalGuardKnown offset) :
    ∀ site ∈ LiteralGuardSites offset, siteAt site.offset = some site := by
  have checked (n : Nat) (all : (LiteralGuardSites n).all
      (fun site => decide (siteAt site.offset = some site)) = true) :
      ∀ site ∈ LiteralGuardSites n, siteAt site.offset = some site :=
    fun site h => of_decide_eq_true (List.all_eq_true.mp all site h)
  rcases known with rfl | rfl | rfl
  · exact checked 199 (by decide +kernel)
  · exact checked 591 (by decide +kernel)
  · exact checked 728 (by decide +kernel)

private theorem literalGuard_short {s : Cpu} {base : Val} {offset : Nat} (known : literalGuardKnown offset)
    (image : ImageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 offset) (live : s.ms = none)
    (target : canonical (base + BitVec.ofNat 64 (offset + 21)) = true) :
    ∃ t trace, Prefix base s t 2 trace ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = base + BitVec.ofNat 64 (offset + if 60 ≤ s.regs.rax.toNat then 21 else 6) ∧ DataTrace (fun _ => False) (fun _ => False) trace := by
  let cmp : Site := ⟨offset, [0x48, 0x83, 0xf8, 0x3c], ⟨.bin .cmp .q (.reg .rax) (.imm 60), 4⟩⟩
  let br : Site := ⟨offset + 4, [0x73, 0x0f], ⟨.jcc .ae 15, 2⟩⟩
  have i0 : siteAt cmp.offset = some cmp := literalGuardSites_exact known cmp (by simp [LiteralGuardSites, cmp])
  have i1 : siteAt br.offset = some br := literalGuardSites_exact known br (by simp [LiteralGuardSites, br])
  have fits : offset + 4 < 2 ^ 64 := by rcases known with rfl | rfl | rfl <;> decide
  have canon : canonical (base + BitVec.ofNat 64 (offset + 6) + 15#64) = true := by
    change canonical (base + BitVec.ofNat 64 (offset + 6) + BitVec.ofNat 64 15) = true
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact target
  obtain ⟨t, trace, ran, tLive, tMem, tRegs, tPC, traceData⟩ := threshold_step_observed .atLeast .rax 60 15 cmp br 4 2
    i0 i1 rfl rfl rfl (by change offset < 2 ^ 64; omega) fits image pc live canon
  refine ⟨t, trace, ran, tLive, tMem, tRegs, ?_, traceData⟩
  rw [tPC]
  change base + BitVec.ofNat 64 (offset + 6) + (if decide (60 ≤ s.regs.rax.toNat) then 15#64 else 0#64) = _
  by_cases wide : 60 ≤ s.regs.rax.toNat
  · simp only [wide, decide_true, ite_true]
    change base + BitVec.ofNat 64 (offset + 6) + BitVec.ofNat 64 15 = _
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  · simp [wide]

private theorem literalGuard_wide {s : Cpu} {base : Val} {offset : Nat} (known : literalGuardKnown offset)
    (image : ImageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 (offset + 21)) (live : s.ms = none)
    (target : canonical (base + BitVec.ofNat 64 (offset + 43)) = true) :
    ∃ t trace, Prefix base s t 2 trace ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = base + BitVec.ofNat 64 (offset + if 256 ≤ s.regs.rax.toNat then 43 else 29) ∧ DataTrace (fun _ => False) (fun _ => False) trace := by
  let cmp : Site := ⟨offset + 21, [0x48, 0x3d, 0, 1, 0, 0], ⟨.bin .cmp .q (.reg .rax) (.imm 256), 6⟩⟩
  let br : Site := ⟨offset + 27, [0x73, 0x0e], ⟨.jcc .ae 14, 2⟩⟩
  have i0 : siteAt cmp.offset = some cmp := literalGuardSites_exact known cmp (by simp [LiteralGuardSites, cmp])
  have i1 : siteAt br.offset = some br := literalGuardSites_exact known br (by simp [LiteralGuardSites, br])
  have fits : offset + 27 < 2 ^ 64 := by rcases known with rfl | rfl | rfl <;> decide
  have canon : canonical (base + BitVec.ofNat 64 (offset + 29) + 14#64) = true := by
    change canonical (base + BitVec.ofNat 64 (offset + 29) + BitVec.ofNat 64 14) = true
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact target
  obtain ⟨t, trace, ran, tLive, tMem, tRegs, tPC, traceData⟩ := threshold_step_observed .atLeast .rax 256 14 cmp br 6 2
    i0 i1 rfl rfl rfl (by change offset + 21 < 2 ^ 64; omega) fits image pc live canon
  refine ⟨t, trace, ran, tLive, tMem, tRegs, ?_, traceData⟩
  rw [tPC]
  change base + BitVec.ofNat 64 (offset + 29) + (if decide (256 ≤ s.regs.rax.toNat) then 14#64 else 0#64) = _
  by_cases wide : 256 ≤ s.regs.rax.toNat
  · simp only [wide, decide_true, ite_true]
    change base + BitVec.ofNat 64 (offset + 29) + BitVec.ofNat 64 14 = _
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  · simp [wide]

theorem literal_header_mode {s : Cpu} {base : Val} {offset : Nat} (known : literalGuardKnown offset)
    (image : ImageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 offset) (live : s.ms = none)
    (targetWide : canonical (base + BitVec.ofNat 64 (offset + 21)) = true)
    (targetLong : canonical (base + BitVec.ofNat 64 (offset + 43)) = true) :
    ∃ t trace, Prefix base s t (if s.regs.rax.toNat < 60 then 2 else 4) trace ∧
      t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = base + BitVec.ofNat 64 (offset + if s.regs.rax.toNat < 60 then 6
        else if s.regs.rax.toNat < 256 then 29 else 43) ∧ DataTrace (fun _ => False) (fun _ => False) trace := by
  obtain ⟨a, first, ran, aLive, aMem, aRegs, aPC, firstData⟩ := literalGuard_short known image pc live targetWide
  by_cases short : s.regs.rax.toNat < 60
  · have notWide : ¬60 ≤ s.regs.rax.toNat := by omega
    simp only [ite_eq_left short]
    rw [ite_eq_right notWide] at aPC
    exact ⟨a, first, ran, aLive, aMem, aRegs, aPC, firstData⟩
  · have wide : 60 ≤ s.regs.rax.toNat := by omega
    rw [ite_eq_left wide] at aPC
    have aImage : ImageLoaded base a.mem := by rwa [aMem]
    obtain ⟨t, second, further, tLive, tMem, tRegs, tPC, secondData⟩ := literalGuard_wide known aImage aPC aLive targetLong
    rw [aRegs] at tPC
    simp only [ite_eq_right short]
    refine ⟨t, first ++ second, ran.append further, tLive, tMem.trans aMem, tRegs.trans aRegs, ?_, firstData.append secondData⟩
    by_cases medium : s.regs.rax.toNat < 256
    · have notLong : ¬256 ≤ s.regs.rax.toNat := by omega
      rw [ite_eq_right notLong] at tPC
      rwa [ite_eq_left medium]
    · have long : 256 ≤ s.regs.rax.toNat := by omega
      rw [ite_eq_left long] at tPC
      rwa [ite_eq_right medium]

end Snappy.CompressBlock.X86_64
