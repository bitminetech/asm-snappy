import SnappyProofs.CompressBlock.X86_64CopyFullStep

namespace Snappy.CompressBlock.X86_64

open X86

private theorem reduce_last_chunk {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 399#64) (live : s.ms = none) :
    let t := subtractRegister s .rax 60 4
    ∃ trace, Prefix base s t 1 trace ∧ t.rip = base + 403#64 ∧ DataTrace (fun _ => False) (fun _ => False) trace := by
  let site : Site := ⟨399, [0x48, 0x83, 0xe8, 0x3c], ⟨.bin .sub .q (.reg .rax) (.imm 60), 4⟩⟩
  have linked : siteAt site.offset = some site := by decide +kernel
  have next := prefix_endpoint (s := s) (m := subtractRegister s .rax 60 4) (site := site)
    linked image pc (by decide) live live (subtractImm_eval s .rax 60 4 live) (by intro bad; cases bad)
  refine ⟨_, next, ?_, DataTrace.observation (DataTrace.empty _ _)⟩
  change s.rip + 4#64 = _
  rw [pc, BitVec.add_assoc]
  rfl

/-- The remainder leaves a single final copy. Lengths 65 through 67
first emit the 60-byte tag and retain lengths 5 through 7. -/
theorem reduce_copy_remainder {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 380#64) (live : s.ms = none)
    (min : 4 ≤ s.regs.rax.toNat) (max : s.regs.rax.toNat < 68)
    (target : canonical (base + 403#64) = true)
    (disjoint : 64 < s.regs.rax.toNat →
      ∀ i < 864, ¬ContainsByte s.regs.r10 3 (base + BitVec.ofNat 64 i)) :
    ∃ t trace, Prefix base s t (if 64 < s.regs.rax.toNat then 6 else 2) trace ∧
      t.rip = base + 403#64 ∧ t.ms = none ∧ 4 ≤ t.regs.rax.toNat ∧ t.regs.rax.toNat ≤ 64 ∧
      (if 64 < s.regs.rax.toNat then
        t.mem = copyTwoMemory s.mem s.regs.r10 (-18) s.regs.r11 ∧
          t.regs = (s.regs.set .r10 (s.regs.r10 + 3)).set .rax (s.regs.rax - 60)
      else t.mem = s.mem ∧ t.regs = s.regs) ∧
      DataTrace (fun _ => False) (ContainsByte s.regs.r10 (if 64 < s.regs.rax.toNat then 3 else 0)) trace ∧
      WrittenSpan trace s.regs.r10 (if 64 < s.regs.rax.toNat then 3 else 0) := by
  obtain ⟨a, firstTrace, checked, aLive, aMem, aRegs, aPC, guardData⟩ := copy_last_chunk_guard image pc live target
  by_cases large : 64 < s.regs.rax.toNat
  · have notShort : ¬s.regs.rax.toNat ≤ 64 := by omega
    rw [ite_eq_right notShort] at aPC
    simp only [ite_eq_left large]
    have aImage : ImageLoaded base a.mem := by rwa [aMem]
    have aDisjoint : ∀ i < 864, ¬ContainsByte a.regs.r10 3 (base + BitVec.ofNat 64 i) := by
      rw [aRegs]
      exact disjoint large
    obtain ⟨b, tagTrace, wrote, bPC, bLive, bRegs, bMem, tagData, tagCoverage⟩ := copy_60_store aImage aPC aLive aDisjoint
    rw [aRegs, aMem] at bMem
    rw [aRegs] at tagData tagCoverage
    have bImage : ImageLoaded base b.mem := by
      rw [bMem]
      exact image_after_copy2 image (disjoint large)
    obtain ⟨endTrace, reduced, finalPC, tailData⟩ := reduce_last_chunk bImage bPC bLive
    let t := subtractRegister b .rax 60 4
    have tRegs : t.regs = (s.regs.set .r10 (s.regs.r10 + 3)).set .rax (s.regs.rax - 60) := by
      change b.regs.set .rax (b.regs.rax - 60) = _
      rw [bRegs, aRegs]
      rfl
    have tLength : t.regs.rax.toNat = s.regs.rax.toNat - 60 := by
      rw [tRegs]
      change (s.regs.rax - 60#64).toNat = _
      rw [BitVec.toNat_sub_of_le]
      · rfl
      · rw [BitVec.le_def]
        change 60 ≤ s.regs.rax.toNat
        omega
    refine ⟨t, firstTrace ++ (tagTrace ++ endTrace), checked.append (wrote.append reduced), finalPC,
      bLive, ?_, ?_, ⟨bMem, tRegs⟩, ?_, tagCoverage.followed.prepend⟩
    · omega
    · omega
    · exact (guardData.weaken (fun _ bad => bad) (fun _ bad => bad.elim)).append
        (tagData.append (tailData.weaken (fun _ bad => bad) (fun _ bad => bad.elim)))
  · have short : s.regs.rax.toNat ≤ 64 := by omega
    rw [ite_eq_left short] at aPC
    simp only [ite_eq_right large]
    exact ⟨a, firstTrace, checked, aPC, aLive, by rwa [aRegs], by rwa [aRegs], ⟨aMem, aRegs⟩, guardData.weaken (fun _ bad => bad) (fun _ bad => bad.elim), WrittenSpan.zero _ _⟩

end Snappy.CompressBlock.X86_64
