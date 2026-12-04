import SnappyProofs.CompressBlock.X86_64CopyChunk
import SnappyProofs.CompressBlock.X86_64TagArithmetic
import SnappyProofs.CompressBlock.X86_64TailOps

namespace Snappy.CompressBlock.X86_64

open X86

def copyTwoTagVal (length : Val) : Val := ((length - 1) <<< (2 : Nat)) ||| 2

private theorem prepare_copy_two {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 457#64) (live : s.ms = none) :
    ∃ t trace, Prefix base s t 3 trace ∧ t.rip = base + 468#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = s.regs.set .rax (copyTwoTagVal s.regs.rax) ∧ DataTrace (fun _ => False) (fun _ => False) trace := by
  let decSite : Site := ⟨457, [0x48, 0xff, 0xc8], advanceTail⟩
  let shiftSite : Site := ⟨460, [0x48, 0xc1, 0xe0, 2], wordShift .shl .rax 2⟩
  let orSite : Site := ⟨464, [0x48, 0x83, 0xc8, 2], ⟨.bin .or .q (.reg .rax) (.imm 2), 4⟩⟩
  let a := decrementTailState s
  let b := step (wordShift .shl .rax 2) a
  let t := step orSite.instruction b
  have i0 : siteAt decSite.offset = some decSite := by decide +kernel
  have i1 : siteAt shiftSite.offset = some shiftSite := by decide +kernel
  have i2 : siteAt orSite.offset = some orSite := by decide +kernel
  have aPC : a.rip = base + 460#64 := by change s.rip + 3#64 = _; rw [pc, BitVec.add_assoc]; rfl
  obtain ⟨bRegs, bMem, bLive, bRip⟩ := shiftLeft_tag a .rax 2 (by decide) live
  have bPC : b.rip = base + 464#64 := by rw [bRip, aPC, BitVec.add_assoc]; rfl
  have bImage : ImageLoaded base b.mem := by rw [bMem]; exact image
  obtain ⟨tRegs, tMem, tLive, tRip⟩ := orImm_tag b .rax 2 4 bLive
  have tPC : t.rip = base + 468#64 := by rw [tRip, bPC, BitVec.add_assoc]; rfl
  have p0 := prefix_endpoint (s := s) (m := a) (site := decSite) i0 image pc (by decide)
    live live (decrementTail_eval s live) (by intro bad; cases bad)
  have p1 := prefix_endpoint (s := a) (m := b) (site := shiftSite) i1 image aPC (by decide)
    live bLive rfl (by intro bad; cases bad)
  have p2 := prefix_endpoint (s := b) (m := t) (site := orSite) i2 bImage bPC (by decide)
    bLive tLive rfl (by intro bad; cases bad)
  refine ⟨t, _, p0.append (p1.append p2), tPC, tLive, tMem.trans bMem, ?_, (DataTrace.observation (DataTrace.empty _ _)).append ((DataTrace.observation (DataTrace.empty _ _)).append (DataTrace.observation (DataTrace.empty _ _)))⟩
  rw [tRegs, bRegs]
  rfl

/-- The final three-byte form stores the computed type-2 tag and the
sixteen-bit copy distance. -/
theorem emit_final_copy_two {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 457#64) (live : s.ms = none)
    (disjoint : ∀ i < 864, ¬ContainsByte s.regs.r10 3 (base + BitVec.ofNat 64 i)) :
    ∃ t trace, Prefix base s t 6 trace ∧ t.rip = base + 480#64 ∧ t.ms = none ∧
      t.regs = (s.regs.set .rax (copyTwoTagVal s.regs.rax)).set .r10 (s.regs.r10 + 3) ∧
      t.mem = copyTwoMemory s.mem s.regs.r10 (copyTwoTagVal s.regs.rax) s.regs.r11 ∧ DataTrace (fun _ => False) (ContainsByte s.regs.r10 3) trace ∧
      WrittenSpan trace s.regs.r10 3 := by
  let head : Site := ⟨468, [0x41, 0x88, 0x02], outputStoreReg .b 0 .rax 3⟩
  let word : Site := ⟨471, [0x66, 0x45, 0x89, 0x5a, 0x01], outputStoreReg .w 1 .r11 5⟩
  let bump : Site := ⟨476, [0x49, 0x83, 0xc2, 0x03], ⟨.bin .add .q (.reg .r10) (.imm 3), 4⟩⟩
  obtain ⟨a, first, computed, aPC, aLive, aMem, aRegs, firstData⟩ := prepare_copy_two image pc live
  have aImage : ImageLoaded base a.mem := by rwa [aMem]
  have aDisjoint : ∀ i < 864, ¬ContainsByte a.regs.r10 3 (base + BitVec.ofNat 64 i) := by
    rw [aRegs]
    exact disjoint
  obtain ⟨t, second, wrote, tPC, tLive, tRegs, tMem, storedTrace, covered⟩ :=
    emit_tag_and_word_observed (offset := 468) (.register .rax) 3 .r11 head word bump
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl rfl rfl
      (by decide) aImage aPC aLive aDisjoint
  rw [aRegs, aMem] at tMem
  rw [aRegs] at tRegs storedTrace covered
  exact ⟨t, first ++ second, computed.append wrote, tPC, tLive, tRegs, tMem,
    (firstData.weaken (fun _ bad => bad) (fun _ bad => bad.elim)).append storedTrace, covered.prepend⟩

end Snappy.CompressBlock.X86_64
