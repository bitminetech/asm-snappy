import SnappyProofs.CompressBlock.X86_64Threshold

namespace Snappy.CompressBlock.X86_64

open X86

set_option maxRecDepth 32768 in
theorem copy_full_chunk_guard {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 355#64) (live : s.ms = none)
    (target : canonical (base + 380#64) = true) :
    ∃ t trace, Prefix base s t 2 trace ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = (base + if s.regs.rax.toNat < 68 then 380#64 else 361#64) ∧ DataTrace (fun _ => False) (fun _ => False) trace := by
  let cmp : Site := ⟨355, [0x48, 0x83, 0xf8, 0x44], ⟨.bin .cmp .q (.reg .rax) (.imm 68), 4⟩⟩
  let br : Site := ⟨359, [0x72, 0x13], ⟨.jcc .b 19, 2⟩⟩
  have i0 : siteAt cmp.offset = some cmp := by decide +kernel
  have i1 : siteAt br.offset = some br := by decide +kernel
  have canon : canonical (base + 361#64 + 19#64) = true := by
    rw [BitVec.add_assoc]
    exact target
  obtain ⟨t, trace, ran, tLive, tMem, tRegs, tPC, observed⟩ := threshold_step_observed .below .rax 68 19 cmp br 4 2
    i0 i1 rfl rfl rfl (by decide) (by decide) image pc live canon
  refine ⟨t, trace, ran, tLive, tMem, tRegs, ?_, observed⟩
  rw [tPC]
  change base + 361#64 + (if decide (s.regs.rax.toNat < 68) then 19#64 else 0#64) = _
  by_cases take : s.regs.rax.toNat < 68 <;> simp [take, BitVec.add_assoc]

set_option maxRecDepth 32768 in
theorem copy_last_chunk_guard {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 380#64) (live : s.ms = none)
    (target : canonical (base + 403#64) = true) :
    ∃ t trace, Prefix base s t 2 trace ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = (base + if s.regs.rax.toNat ≤ 64 then 403#64 else 386#64) ∧ DataTrace (fun _ => False) (fun _ => False) trace := by
  let cmp : Site := ⟨380, [0x48, 0x83, 0xf8, 0x40], ⟨.bin .cmp .q (.reg .rax) (.imm 64), 4⟩⟩
  let br : Site := ⟨384, [0x76, 0x11], ⟨.jcc .be 17, 2⟩⟩
  have i0 : siteAt cmp.offset = some cmp := by decide +kernel
  have i1 : siteAt br.offset = some br := by decide +kernel
  have canon : canonical (base + 386#64 + 17#64) = true := by
    rw [BitVec.add_assoc]
    exact target
  obtain ⟨t, trace, ran, tLive, tMem, tRegs, tPC, observed⟩ := threshold_step_observed .atMost .rax 64 17 cmp br 4 2
    i0 i1 rfl rfl rfl (by decide) (by decide) image pc live canon
  refine ⟨t, trace, ran, tLive, tMem, tRegs, ?_, observed⟩
  rw [tPC]
  change base + 386#64 + (if decide (s.regs.rax.toNat ≤ 64) then 17#64 else 0#64) = _
  by_cases take : s.regs.rax.toNat ≤ 64 <;> simp [take, BitVec.add_assoc]

set_option maxRecDepth 32768 in
theorem copy_short_length_guard {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 403#64) (live : s.ms = none)
    (target : canonical (base + 457#64) = true) :
    ∃ t trace, Prefix base s t 2 trace ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = (base + if 12 ≤ s.regs.rax.toNat then 457#64 else 409#64) ∧ DataTrace (fun _ => False) (fun _ => False) trace := by
  let cmp : Site := ⟨403, [0x48, 0x83, 0xf8, 0xc], ⟨.bin .cmp .q (.reg .rax) (.imm 12), 4⟩⟩
  let br : Site := ⟨407, [0x73, 0x30], ⟨.jcc .ae 48, 2⟩⟩
  have i0 : siteAt cmp.offset = some cmp := by decide +kernel
  have i1 : siteAt br.offset = some br := by decide +kernel
  have canon : canonical (base + 409#64 + 48#64) = true := by
    rw [BitVec.add_assoc]
    exact target
  obtain ⟨t, trace, ran, tLive, tMem, tRegs, tPC, observed⟩ := threshold_step_observed .atLeast .rax 12 48 cmp br 4 2
    i0 i1 rfl rfl rfl (by decide) (by decide) image pc live canon
  refine ⟨t, trace, ran, tLive, tMem, tRegs, ?_, observed⟩
  rw [tPC]
  change base + 409#64 + (if decide (12 ≤ s.regs.rax.toNat) then 48#64 else 0#64) = _
  by_cases take : 12 ≤ s.regs.rax.toNat <;> simp [take, BitVec.add_assoc]

set_option maxRecDepth 32768 in
theorem copy_short_distance_guard {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 409#64) (live : s.ms = none)
    (target : canonical (base + 457#64) = true) :
    ∃ t trace, Prefix base s t 2 trace ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = (base + if 2048 ≤ s.regs.r11.toNat then 457#64 else 418#64) ∧ DataTrace (fun _ => False) (fun _ => False) trace := by
  let cmp : Site := ⟨409, [0x49, 0x81, 0xfb, 0x0, 0x8, 0x0, 0x0], ⟨.bin .cmp .q (.reg .r11) (.imm 2048), 7⟩⟩
  let br : Site := ⟨416, [0x73, 0x27], ⟨.jcc .ae 39, 2⟩⟩
  have i0 : siteAt cmp.offset = some cmp := by decide +kernel
  have i1 : siteAt br.offset = some br := by decide +kernel
  have canon : canonical (base + 418#64 + 39#64) = true := by
    rw [BitVec.add_assoc]
    exact target
  obtain ⟨t, trace, ran, tLive, tMem, tRegs, tPC, observed⟩ := threshold_step_observed .atLeast .r11 2048 39 cmp br 7 2
    i0 i1 rfl rfl rfl (by decide) (by decide) image pc live canon
  refine ⟨t, trace, ran, tLive, tMem, tRegs, ?_, observed⟩
  rw [tPC]
  change base + 418#64 + (if decide (2048 ≤ s.regs.r11.toNat) then 39#64 else 0#64) = _
  by_cases take : 2048 ≤ s.regs.r11.toNat <;> simp [take, BitVec.add_assoc]

set_option maxRecDepth 32768 in
theorem first_literal_short_guard {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 199#64) (live : s.ms = none)
    (target : canonical (base + 220#64) = true) :
    ∃ t trace, Prefix base s t 2 trace ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = (base + if 60 ≤ s.regs.rax.toNat then 220#64 else 205#64) ∧ DataTrace (fun _ => False) (fun _ => False) trace := by
  let cmp : Site := ⟨199, [0x48, 0x83, 0xf8, 0x3c], ⟨.bin .cmp .q (.reg .rax) (.imm 60), 4⟩⟩
  let br : Site := ⟨203, [0x73, 0xf], ⟨.jcc .ae 15, 2⟩⟩
  have i0 : siteAt cmp.offset = some cmp := by decide +kernel
  have i1 : siteAt br.offset = some br := by decide +kernel
  have canon : canonical (base + 205#64 + 15#64) = true := by
    rw [BitVec.add_assoc]
    exact target
  obtain ⟨t, trace, ran, tLive, tMem, tRegs, tPC, observed⟩ := threshold_step_observed .atLeast .rax 60 15 cmp br 4 2
    i0 i1 rfl rfl rfl (by decide) (by decide) image pc live canon
  refine ⟨t, trace, ran, tLive, tMem, tRegs, ?_, observed⟩
  rw [tPC]
  change base + 205#64 + (if decide (60 ≤ s.regs.rax.toNat) then 15#64 else 0#64) = _
  by_cases take : 60 ≤ s.regs.rax.toNat <;> simp [take, BitVec.add_assoc]

end Snappy.CompressBlock.X86_64
