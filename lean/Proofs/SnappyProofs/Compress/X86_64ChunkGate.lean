import SnappyProofs.Compress.X86_64RegisterOps

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access Site readOperandAccess)

def chunkCheckTrace (base target : Val) : List Access :=
  [.fetch (base + 150) 3, .retire (base + 153), .fetch (base + 153) 2, .retire target]

def chunkLimitTrace (base : Val) : List Access :=
  [.fetch (base + 155) 3, .retire (base + 158), .fetch (base + 158) 3, .retire (base + 161),
    .fetch (base + 161) 5, .retire (base + 166), .fetch (base + 166) 3, .retire (base + 169),
    .fetch (base + 169) 4, .retire (base + 173)]

def chunkWidth (cpu : Cpu) : Nat := min (cpu.regs.r12.toNat - cpu.regs.r15.toNat) 65536

theorem replay_chunk_check {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 150#64) (live : s.ms = none) (target : canonical (base + 209#64) = true) :
    ∃ finish, Path base s finish 2 (chunkCheckTrace base finish.rip) ∧
      finish.rip = (if s.regs.r12.toNat ≤ s.regs.r15.toNat then base + 209#64 else base + 155#64) ∧
      finish.ms = none ∧ finish.mem = s.mem ∧ finish.regs = s.regs := by
  let a := cmpWord s s.regs.r15 s.regs.r12 3
  have pcA : a.rip = base + 153#64 := by change s.rip + 3#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have afterA : a.rip + 2#64 = base + 155#64 := by rw [pcA, BitVec.add_assoc]; rfl
  have taken : a.rip + 2#64 + 54#64 = base + 209#64 := by rw [afterA, BitVec.add_assoc]; rfl
  let finish := a.setRip (if s.regs.r12.toNat ≤ s.regs.r15.toNat then base + 209#64 else base + 155#64)
  have branch : step ⟨.jcc .ae 54#64, 2⟩ a = finish := by
    rw [jump_if a .ae 54#64 2 live (by change canonical (a.rip + 2#64 + 54#64) = true; rw [taken]; exact target)]
    have choice : Cc.ae.eval a.flags = decide (s.regs.r12.toNat ≤ s.regs.r15.toNat) := by
      change (!(Flags.sub .q s.regs.r15 s.regs.r12 s.flags).cf) = _
      rw [compare_borrow]
      apply Bool.eq_iff_iff.mpr
      simp
    change a.setRip (if Cc.ae.eval a.flags then a.rip + 2#64 + 54#64 else a.rip + 2#64) = finish
    rw [taken, afterA, choice]
    simp [finish]
  have encA : siteAt 150 = some ⟨150, [0x4d, 0x39, 0xe7], ⟨.bin .cmp .q (.reg .r15) (.reg .r12), 3⟩⟩ := by decide +kernel
  have encB : siteAt 153 = some ⟨153, [0x73, 0x36], ⟨.jcc .ae 54, 2⟩⟩ := by decide +kernel
  have first := Path.atInstruction (before := s) (after := a) encA image pc live (compare_regs s .r15 .r12 3 live) live
  have second := Path.atInstruction (before := a) (after := finish) encB image pcA live branch live
  refine ⟨finish, ?_, rfl, live, rfl, rfl⟩
  simpa [chunkCheckTrace, wrapperObservation, Site.observation, Site.dataAccesses, readOperandAccess, pc, pcA] using first.append second

theorem replay_chunk_limit {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 155#64) (live : s.ms = none)
    (more : s.regs.r15.toNat < s.regs.r12.toNat) :
    ∃ finish, Path base s finish 5 (chunkLimitTrace base) ∧ finish.rip = base + 173#64 ∧
      finish.ms = none ∧ finish.mem = s.mem ∧ finish.regs.rax = BitVec.ofNat 64 (chunkWidth s) ∧
      (∀ r : GPR, r ≠ .rax → r ≠ .rcx → finish.regs.get r = s.regs.get r) := by
  let a := moveWord s .rax s.regs.r12 3
  let b := subRegister a .rax .r15 3
  let c := assign b .rcx 65536#64 5
  let d := cmpWord c c.regs.rax c.regs.rcx 3
  let finish := assign d .rax (if Cc.a.eval d.flags then d.regs.rcx else d.regs.rax) 4
  have pcA : a.rip = base + 158#64 := by change s.rip + 3#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have pcB : b.rip = base + 161#64 := by change a.rip + 3#64 = _; rw [pcA, BitVec.add_assoc]; rfl
  have pcC : c.rip = base + 166#64 := by change b.rip + 5#64 = _; rw [pcB, BitVec.add_assoc]; rfl
  have pcD : d.rip = base + 169#64 := by change c.rip + 3#64 = _; rw [pcC, BitVec.add_assoc]; rfl
  have pcF : finish.rip = base + 173#64 := by change d.rip + 4#64 = _; rw [pcD, BitVec.add_assoc]; rfl
  have encA : siteAt 155 = some ⟨155, [0x4c, 0x89, 0xe0], ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩⟩ := by decide +kernel
  have encB : siteAt 158 = some ⟨158, [0x4c, 0x29, 0xf8], ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩⟩ := by decide +kernel
  have encC : siteAt 161 = some ⟨161, [0xb9, 0, 0, 1, 0], ⟨.mov .d (.reg .rcx) (.imm 65536), 5⟩⟩ := by decide +kernel
  have encD : siteAt 166 = some ⟨166, [0x48, 0x39, 0xc8], ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩⟩ := by decide +kernel
  have encF : siteAt 169 = some ⟨169, [0x48, 0x0f, 0x47, 0xc1], ⟨.cmov .a .q .rax (.reg .rcx), 4⟩⟩ := by decide +kernel
  have first := Path.atInstruction (before := s) (after := a) encA image pc live (move_register s .rax .r12 3 live) live
  have second := Path.atInstruction (before := a) (after := b) encB image pcA live (subtract_register a .rax .r15 3 live) live
  have third := Path.atInstruction (before := b) (after := c) encC image pcB live (literal32 b .rcx 65536 5 live) live
  have fourth := Path.atInstruction (before := c) (after := d) encD image pcC live (compare_regs c .rax .rcx 3 live) live
  have fifth := Path.atInstruction (before := d) (after := finish) encF image pcD live (cmov_register d .a .rax .rcx 4 live) live
  refine ⟨finish, ?_, pcF, live, rfl, ?_, ?_⟩
  · simpa [chunkLimitTrace, wrapperObservation, Site.observation, Site.dataAccesses, readOperandAccess, pc, pcA, pcB, pcC, pcD, pcF] using
      first.append (second.append (third.append (fourth.append fifth)))
  · change (if Cc.a.eval (Flags.sub .q c.regs.rax c.regs.rcx c.flags) then c.regs.rcx else c.regs.rax) = _
    rw [compare_above]
    have total : c.regs.rax = s.regs.r12 - s.regs.r15 := rfl
    have cap : c.regs.rcx = 65536#64 := rfl
    rw [total, cap]
    have left : (s.regs.r12 - s.regs.r15).toNat = s.regs.r12.toNat - s.regs.r15.toNat :=
      BitVec.toNat_sub_of_le (Nat.le_of_lt more)
    by_cases large : 65536 < s.regs.r12.toNat - s.regs.r15.toNat
    · have decision : decide ((65536#64).toNat < (s.regs.r12 - s.regs.r15).toNat) = true := by
        rw [left]; exact decide_eq_true large
      rw [decision, chunkWidth, Nat.min_eq_right (by omega)]
      rfl
    · have decision : decide ((65536#64).toNat < (s.regs.r12 - s.regs.r15).toNat) = false := by
        rw [left]; exact decide_eq_false large
      rw [decision, chunkWidth, Nat.min_eq_left (by omega)]
      rw [← left, BitVec.ofNat_toNat]
      rfl
  · intro reg a1 a2
    cases reg <;> first | contradiction | rfl

end Snappy.Compress.X86_64
