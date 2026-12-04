import SnappyProofs.CompressBlock.X86_64CopyChunk

namespace Snappy.CompressBlock.X86_64

open X86

def longLiteralSites (offset : Nat) : List Site :=
  [⟨offset, [0x41, 0xc6, 0x02, 0xf4], outputStoreImm .b 0 (-12) 4⟩,
   ⟨offset + 4, [0x66, 0x41, 0x89, 0x42, 1], outputStoreReg .w 1 .rax 5⟩,
   ⟨offset + 9, [0x49, 0x83, 0xc2, 3], ⟨.bin .add .q (.reg .r10) (.imm 3), 4⟩⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem longLiteralSites_exact {offset : Nat}
    (known : offset = 242 ∨ offset = 634 ∨ offset = 771) :
    ∀ site ∈ longLiteralSites offset, siteAt site.offset = some site := by
  have checked (n : Nat) (all : (longLiteralSites n).all
      (fun site => decide (siteAt site.offset = some site)) = true) :
      ∀ site ∈ longLiteralSites n, siteAt site.offset = some site :=
    fun site h => of_decide_eq_true (List.all_eq_true.mp all site h)
  rcases known with rfl | rfl | rfl
  · exact checked 242 (by decide +kernel)
  · exact checked 634 (by decide +kernel)
  · exact checked 771 (by decide +kernel)

theorem write_long_literal_tag {s : Cpu} {base : Val} {offset : Nat}
    (known : offset = 242 ∨ offset = 634 ∨ offset = 771) (image : ImageLoaded base s.mem)
    (pc : s.rip = base + BitVec.ofNat 64 offset) (live : s.ms = none)
    (disjoint : ∀ i < 864, ¬ContainsByte s.regs.r10 3 (base + BitVec.ofNat 64 i)) :
    ∃ t trace, Prefix base s t 3 trace ∧ t.rip = base + BitVec.ofNat 64 (offset + 13) ∧ t.ms = none ∧
      t.regs = s.regs.set .r10 (s.regs.r10 + 3) ∧ t.mem = copyTwoMemory s.mem s.regs.r10 (-12) s.regs.rax ∧
      DataTrace (fun _ => False) (ContainsByte s.regs.r10 3) trace ∧
      WrittenSpan trace s.regs.r10 3 := by
  let head : Site := ⟨offset, [0x41, 0xc6, 0x02, 0xf4], outputStoreImm .b 0 (-12) 4⟩
  let word : Site := ⟨offset + 4, [0x66, 0x41, 0x89, 0x42, 1], outputStoreReg .w 1 .rax 5⟩
  let bump : Site := ⟨offset + 9, [0x49, 0x83, 0xc2, 3], ⟨.bin .add .q (.reg .r10) (.imm 3), 4⟩⟩
  have headLinked : siteAt head.offset = some head := longLiteralSites_exact known head (by simp [longLiteralSites, head])
  have wordLinked : siteAt word.offset = some word := longLiteralSites_exact known word (by simp [longLiteralSites, word])
  have bumpLinked : siteAt bump.offset = some bump := longLiteralSites_exact known bump (by simp [longLiteralSites, bump])
  have room : offset + 4 + 5 < 2 ^ 64 := by rcases known with rfl | rfl | rfl <;> decide
  exact emit_tag_and_word_observed (offset := offset) (.immediate (-12)) 4 .rax head word bump
    headLinked wordLinked bumpLinked rfl rfl rfl rfl rfl rfl room image pc live disjoint

end Snappy.CompressBlock.X86_64
