import SnappyProofs.CompressBlock.X86_64CopyChunk

namespace Snappy.CompressBlock.X86_64

open X86

set_option maxRecDepth 32768 in
theorem copy_64_store {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 361#64) (live : s.ms = none)
    (disjoint : ∀ i < 864, ¬ContainsByte s.regs.r10 3 (base + BitVec.ofNat 64 i)) :
    ∃ t trace, Prefix base s t 3 trace ∧ t.rip = base + 374#64 ∧ t.ms = none ∧
      t.regs = s.regs.set .r10 (s.regs.r10 + 3) ∧ t.mem = copyTwoMemory s.mem s.regs.r10 (-2) s.regs.r11 ∧ DataTrace (fun _ => False) (ContainsByte s.regs.r10 3) trace ∧ WrittenSpan trace s.regs.r10 3 := by
  let head : Site := ⟨361, [0x41, 0xc6, 0x02, 0xfe], outputStoreImm .b 0 (-2) 4⟩
  let dist : Site := ⟨365, [0x66, 0x45, 0x89, 0x5a, 0x01], outputStoreReg .w 1 .r11 5⟩
  let next : Site := ⟨370, [0x49, 0x83, 0xc2, 0x03], ⟨.bin .add .q (.reg .r10) (.imm 3), 4⟩⟩
  exact emit_tag_and_word_observed (offset := 361) (.immediate (-2)) 4 .r11 head dist next
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl rfl rfl rfl rfl (by decide) image pc live disjoint

set_option maxRecDepth 32768 in
theorem copy_60_store {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 386#64) (live : s.ms = none)
    (disjoint : ∀ i < 864, ¬ContainsByte s.regs.r10 3 (base + BitVec.ofNat 64 i)) :
    ∃ t trace, Prefix base s t 3 trace ∧ t.rip = base + 399#64 ∧ t.ms = none ∧
      t.regs = s.regs.set .r10 (s.regs.r10 + 3) ∧ t.mem = copyTwoMemory s.mem s.regs.r10 (-18) s.regs.r11 ∧ DataTrace (fun _ => False) (ContainsByte s.regs.r10 3) trace ∧ WrittenSpan trace s.regs.r10 3 := by
  let head : Site := ⟨386, [0x41, 0xc6, 0x02, 0xee], outputStoreImm .b 0 (-18) 4⟩
  let dist : Site := ⟨390, [0x66, 0x45, 0x89, 0x5a, 0x01], outputStoreReg .w 1 .r11 5⟩
  let next : Site := ⟨395, [0x49, 0x83, 0xc2, 0x03], ⟨.bin .add .q (.reg .r10) (.imm 3), 4⟩⟩
  exact emit_tag_and_word_observed (offset := 386) (.immediate (-18)) 4 .r11 head dist next
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl rfl rfl rfl rfl (by decide) image pc live disjoint

end Snappy.CompressBlock.X86_64
