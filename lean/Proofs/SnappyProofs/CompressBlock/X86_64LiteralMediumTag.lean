import SnappyProofs.CompressBlock.X86_64TagPair
import SnappyProofs.CompressBlock.X86_64RegisterOps

namespace Snappy.CompressBlock.X86_64

open X86

def mediumLiteralSites (offset : Nat) : List Site :=
  [⟨offset, [0x41, 0xc6, 0x02, 0xf0], outputStoreImm .b 0 (-16) 4⟩,
   ⟨offset + 4, [0x41, 0x88, 0x42, 1], outputStoreReg .b 1 .rax 4⟩,
   ⟨offset + 8, [0x49, 0x83, 0xc2, 2], ⟨.bin .add .q (.reg .r10) (.imm 2), 4⟩⟩,
   ⟨offset + 12, [0xeb, 0x0d], ⟨.jmp (.rel 13), 2⟩⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem mediumLiteralSites_exact {offset : Nat}
    (known : offset = 228 ∨ offset = 620 ∨ offset = 757) :
    ∀ site ∈ mediumLiteralSites offset, siteAt site.offset = some site := by
  have checked (n : Nat) (all : (mediumLiteralSites n).all
      (fun site => decide (siteAt site.offset = some site)) = true) :
      ∀ site ∈ mediumLiteralSites n, siteAt site.offset = some site :=
    fun site h => of_decide_eq_true (List.all_eq_true.mp all site h)
  rcases known with rfl | rfl | rfl
  · exact checked 228 (by decide +kernel)
  · exact checked 620 (by decide +kernel)
  · exact checked 757 (by decide +kernel)

theorem write_medium_literal_tag {s : Cpu} {base : Val} {offset : Nat}
    (known : offset = 228 ∨ offset = 620 ∨ offset = 757) (image : ImageLoaded base s.mem)
    (pc : s.rip = base + BitVec.ofNat 64 offset) (live : s.ms = none)
    (target : canonical (base + BitVec.ofNat 64 (offset + 27)) = true)
    (disjoint : ∀ i < 864, ¬ContainsByte s.regs.r10 2 (base + BitVec.ofNat 64 i)) :
    ∃ t trace, Prefix base s t 4 trace ∧ t.rip = base + BitVec.ofNat 64 (offset + 27) ∧ t.ms = none ∧
      t.regs = s.regs.set .r10 (s.regs.r10 + 2) ∧ t.mem = twoTagMemory s.mem s.regs.r10 (-16) s.regs.rax ∧
      DataTrace (fun _ => False) (ContainsByte s.regs.r10 2) trace ∧
      WrittenSpan trace s.regs.r10 2 := by
  let head : Site := ⟨offset, [0x41, 0xc6, 0x02, 0xf0], outputStoreImm .b 0 (-16) 4⟩
  let word : Site := ⟨offset + 4, [0x41, 0x88, 0x42, 1], outputStoreReg .b 1 .rax 4⟩
  let bump : Site := ⟨offset + 8, [0x49, 0x83, 0xc2, 2], ⟨.bin .add .q (.reg .r10) (.imm 2), 4⟩⟩
  let jump : Site := ⟨offset + 12, [0xeb, 0x0d], ⟨.jmp (.rel 13), 2⟩⟩
  have headLinked : siteAt head.offset = some head :=
    mediumLiteralSites_exact known head (by simp [mediumLiteralSites, head])
  have wordLinked : siteAt word.offset = some word :=
    mediumLiteralSites_exact known word (by simp [mediumLiteralSites, word])
  have bumpLinked : siteAt bump.offset = some bump :=
    mediumLiteralSites_exact known bump (by simp [mediumLiteralSites, bump])
  have jumpLinked : siteAt jump.offset = some jump :=
    mediumLiteralSites_exact known jump (by simp [mediumLiteralSites, jump])
  have room : offset + 12 < 2 ^ 64 := by rcases known with rfl | rfl | rfl <;> decide
  obtain ⟨a, before, emitted, aPC, aMem, aLive, aRegs, observed, covered⟩ :=
    emit_tag_pair_observed (.immediate (-16)) .rax 4 head word bump headLinked wordLinked bumpLinked
      rfl rfl rfl rfl rfl (by change offset < 2 ^ 64; omega) (by change offset + 4 < 2 ^ 64; omega)
      (by change offset + 8 < 2 ^ 64; omega) pc image live disjoint
  change a.rip = base + BitVec.ofNat 64 (offset + 12) at aPC
  let t := tableAt a (base + BitVec.ofNat 64 (offset + 27))
  have aImage : ImageLoaded base a.mem := by
    rw [aMem]
    exact image_after_tag_pair image disjoint
  have aJump : a.rip + BitVec.ofNat 64 2 + (13 : Val) = base + BitVec.ofNat 64 (offset + 27) := by
    change a.rip + BitVec.ofNat 64 2 + BitVec.ofNat 64 13 = _
    rw [aPC, BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
  have aTarget : canonical (a.rip + BitVec.ofNat 64 2 + (13 : Val)) = true := by
    rw [aJump]
    exact target
  have eval : step jump.instruction a = t := by
    change step ⟨.jmp (.rel 13), 2⟩ a = _
    rw [directJump_eval a 13 2 aLive aTarget, aJump]
  have last := prefix_endpoint (s := a) (m := t) (site := jump) jumpLinked aImage aPC room aLive aLive eval
    (by intro bad; cases bad)
  exact ⟨t, before ++ jump.observation a t, emitted.append last, rfl, aLive, aRegs, aMem,
    observed.append (DataTrace.observation (DataTrace.empty _ _)), covered.followed⟩

end Snappy.CompressBlock.X86_64
