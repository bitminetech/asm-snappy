import SnappyProofs.CompressBlock.X86_64ScopedPrefix
import SnappyProofs.CompressBlock.X86_64DataTrace

namespace Snappy.CompressBlock.X86_64

open X86

/-- The six saved registers and one cursor spill occupy the 56
bytes immediately below the caller's return address. -/
def StackCodeSeparate (base stack : Val) : Prop :=
  ∀ i < 864, ∀ depth < 7, ∀ j < 8,
    base + BitVec.ofNat 64 i ≠ stack - BitVec.ofNat 64 (8 * (depth + 1)) + BitVec.ofNat 64 j

def SavedStackByte (stack : Val) (addr : Val) : Prop := ContainsByte (stack - 56#64) 56 addr

theorem savedStackByte_slot {stack : Val} {depth byte : Nat} (within : depth < 7) (width : byte < 8) :
    SavedStackByte stack (stack - BitVec.ofNat 64 (8 * (depth + 1)) + BitVec.ofNat 64 byte) := by
  have offset : 8 * (depth + 1) + (56 - 8 * (depth + 1) + byte) = 56 + byte := by omega
  refine ⟨56 - 8 * (depth + 1) + byte, by omega, ?_⟩
  have converted := congrArg (BitVec.ofNat 64) offset
  simp only [← BitVec.ofNat_add_ofNat] at converted
  change BitVec.ofNat 64 (8 * (depth + 1)) + (BitVec.ofNat 64 (56 - 8 * (depth + 1)) + BitVec.ofNat 64 byte) =
    56#64 + BitVec.ofNat 64 byte at converted
  bv_omega

def pushState (s : Cpu) (reg : GPR) (len : Nat) : Cpu :=
  let sp := s.regs.rsp - 8#64
  { s with
    regs := s.regs.set .rsp sp
    mem := s.mem.writeSize .q sp (s.regs.get reg)
    rip := s.rip + BitVec.ofNat 64 len }

set_option linter.unusedSimpArgs false in
theorem push_eval (s : Cpu) (reg : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.push .q (.reg reg), len⟩ s = pushState s reg len := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.push, Cpu.readOperand, Cpu.getReg,
    Cpu.writeMem, Cpu.setReg, Cpu.setRip, Value.trunc_q, Value.writeView, Size.bytes, pushState, Regs.get]

private theorem preserve_code_on_push {s : Cpu} {base stack : Val} {depth : Nat}
    (load : ImageLoaded base s.mem) (separate : StackCodeSeparate base stack)
    (depthBound : depth < 7) (sp : s.regs.rsp = stack - BitVec.ofNat 64 (8 * depth))
    (reg : GPR) (len : Nat) : ImageLoaded base (pushState s reg len).mem := by
  have address : s.regs.rsp - 8#64 = stack - BitVec.ofNat 64 (8 * (depth + 1)) := by
    rw [sp, Nat.mul_add, ← BitVec.ofNat_add_ofNat]
    bv_omega
  change ImageLoaded base (s.mem.writeSize .q (s.regs.rsp - 8#64) (s.regs.get reg))
  rw [address]
  apply image_after_word_of_extent load
  intro offset within ⟨i, hi, equal⟩
  exact separate offset within depth depthBound i hi equal

private theorem push_at {s : Cpu} {base stack : Val} {depth off len : Nat} {reg : GPR} {bytes : List UInt8}
    (encoded : siteAt off = some ⟨off, bytes, ⟨.push .q (.reg reg), len⟩⟩)
    (image : ImageLoaded base s.mem) (separate : StackCodeSeparate base stack)
    (within : off < 2 ^ 64) (depthBound : depth < 7)
    (pc : s.rip = base + BitVec.ofNat 64 off) (live : s.ms = none)
    (sp : s.regs.rsp = stack - BitVec.ofNat 64 (8 * depth)) :
    let next := pushState s reg len
    let site : Site := ⟨off, bytes, ⟨.push .q (.reg reg), len⟩⟩
    Prefix base s next 1 (site.observation s next) ∧
      ImageLoaded base next.mem ∧ next.ms = none ∧ next.rip = base + BitVec.ofNat 64 (off + len) ∧
      next.regs.rsp = stack - BitVec.ofNat 64 (8 * (depth + 1)) ∧
      DataTrace (fun _ => False) (SavedStackByte stack) (site.observation s next) ∧
      (∀ known : Val → Prop, (∀ loc, SavedStackByte stack loc → ¬known loc) →
        ScopedPrefix base known s next 1 (site.observation s next) known) ∧
      (∀ loc, ContainsByte (stack - BitVec.ofNat 64 (8 * (depth + 1))) 8 loc →
        WrittenBytes (site.observation s next) loc) := by
  dsimp only
  have step' : Retirement base ⟨off, bytes, ⟨.push .q (.reg reg), len⟩⟩ s (pushState s reg len) :=
    ⟨fetched_at encoded image pc within, push_eval s reg len live, live, live⟩
  have grants :
      DataTrace (fun _ => False) (SavedStackByte stack)
        ((Site.mk off bytes ⟨.push .q (.reg reg), len⟩).observation s (pushState s reg len)) := by
    apply DataTrace.observation
    apply DataTrace.single
    intro i hi
    change SavedStackByte stack (s.regs.rsp - 8#64 + BitVec.ofNat 64 i)
    have addr : s.regs.rsp - 8#64 = stack - BitVec.ofNat 64 (8 * (depth + 1)) := by
      rw [sp, Nat.mul_add, ← BitVec.ofNat_add_ofNat]
      bv_omega
    rw [addr]
    exact savedStackByte_slot depthBound hi
  refine ⟨Prefix.one step' (by intro ne; cases ne), preserve_code_on_push image separate depthBound sp reg len,
    live, ?_, ?_, grants, ?_, ?_⟩
  · change s.rip + BitVec.ofNat 64 len = _
    rw [pc, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  · change s.regs.rsp - 8#64 = _
    rw [sp, Nat.mul_add, ← BitVec.ofNat_add_ofNat]
    bv_omega
  · intro known apart
    exact ScopedPrefix.onePush step' .q (.reg reg) rfl grants apart (fun _ bad => bad)
  · intro loc covered
    apply (Site.writes_exact step'.linked).mpr
    apply Or.inr
    change ContainsByte (s.regs.rsp - 8#64) 8 loc
    have address : s.regs.rsp - 8#64 = stack - BitVec.ofNat 64 (8 * (depth + 1)) := by
      rw [sp, Nat.mul_add, ← BitVec.ofNat_add_ofNat]
      bv_omega
    rwa [address]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
/-- The linked prologue makes six pushes, preserving the image and
reaching the stack adjustment with the exact saved-word writes. -/
theorem save_registers {s : Cpu} {base : Val} (pc : s.rip = base) (live : s.ms = none)
    (image : ImageLoaded base s.mem) (separate : StackCodeSeparate base s.regs.rsp) :
    let saved := pushState (pushState (pushState (pushState (pushState (pushState
      s .rbx 1) .rbp 1) .r12 2) .r13 2) .r14 2) .r15 2
    ∃ trace, Prefix base s saved 6 trace ∧ ImageLoaded base saved.mem ∧
      saved.rip = base + 10#64 ∧ saved.regs.rsp = s.regs.rsp - 48#64 ∧ saved.ms = none ∧
      DataTrace (fun _ => False) (SavedStackByte s.regs.rsp) trace ∧
      (∀ known : Val → Prop, (∀ loc, SavedStackByte s.regs.rsp loc → ¬known loc) →
        ScopedPrefix base known s saved 6 trace known) ∧
      (∀ loc, ContainsByte (s.regs.rsp - 48#64) 48 loc → WrittenBytes trace loc) := by
  have e0 : siteAt 0 = some ⟨0, [0x53], ⟨.push .q (.reg .rbx), 1⟩⟩ := by decide +kernel
  have e1 : siteAt 1 = some ⟨1, [0x55], ⟨.push .q (.reg .rbp), 1⟩⟩ := by decide +kernel
  have e2 : siteAt 2 = some ⟨2, [0x41, 0x54], ⟨.push .q (.reg .r12), 2⟩⟩ := by decide +kernel
  have e3 : siteAt 4 = some ⟨4, [0x41, 0x55], ⟨.push .q (.reg .r13), 2⟩⟩ := by decide +kernel
  have e4 : siteAt 6 = some ⟨6, [0x41, 0x56], ⟨.push .q (.reg .r14), 2⟩⟩ := by decide +kernel
  have e5 : siteAt 8 = some ⟨8, [0x41, 0x57], ⟨.push .q (.reg .r15), 2⟩⟩ := by decide +kernel
  obtain ⟨p0, i0, l0, c0, s0, d0, scope0, written0⟩ := push_at (depth := 0) e0 image separate (by decide) (by decide)
    (by simpa using pc) live (by simp)
  obtain ⟨p1, i1, l1, c1, s1, d1, scope1, written1⟩ := push_at (depth := 1) e1 i0 separate (by decide) (by decide) c0 l0 s0
  obtain ⟨p2, i2, l2, c2, s2, d2, scope2, written2⟩ := push_at (depth := 2) e2 i1 separate (by decide) (by decide) c1 l1 s1
  obtain ⟨p3, i3, l3, c3, s3, d3, scope3, written3⟩ := push_at (depth := 3) e3 i2 separate (by decide) (by decide) c2 l2 s2
  obtain ⟨p4, i4, l4, c4, s4, d4, scope4, written4⟩ := push_at (depth := 4) e4 i3 separate (by decide) (by decide) c3 l3 s3
  obtain ⟨p5, i5, l5, c5, s5, d5, scope5, written5⟩ := push_at (depth := 5) e5 i4 separate (by decide) (by decide) c4 l4 s4
  refine ⟨_, p0.append (p1.append (p2.append (p3.append (p4.append p5)))), i5, c5, s5, l5, d0.append (d1.append (d2.append (d3.append (d4.append d5)))),
    fun known apart => (scope0 known apart).append ((scope1 known apart).append ((scope2 known apart).append
      ((scope3 known apart).append ((scope4 known apart).append (scope5 known apart))))), ?_⟩
  intro loc ⟨offset, bound, equal⟩
  have lane (slot : Nat) (small : offset - slot < 8) (before : slot ≤ offset) :
      ContainsByte (s.regs.rsp - 48#64 + BitVec.ofNat 64 slot) 8 loc := by
    refine ⟨offset - slot, small, ?_⟩
    rw [equal, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_sub_of_le before]
  have bank :
      ContainsByte (s.regs.rsp - 8#64) 8 loc ∨ ContainsByte (s.regs.rsp - 16#64) 8 loc ∨
      ContainsByte (s.regs.rsp - 24#64) 8 loc ∨ ContainsByte (s.regs.rsp - 32#64) 8 loc ∨
      ContainsByte (s.regs.rsp - 40#64) 8 loc ∨ ContainsByte (s.regs.rsp - 48#64) 8 loc := by
    by_cases low : offset < 8
    · exact .inr (.inr (.inr (.inr (.inr ⟨offset, low, equal⟩))))
    by_cases next : offset < 16
    · have present := lane 8 (by omega) (by omega)
      change ContainsByte (s.regs.rsp - 48#64 + 8#64) 8 loc at present
      rw [show s.regs.rsp - 48#64 + 8#64 = s.regs.rsp - 40#64 by bv_omega] at present
      exact .inr (.inr (.inr (.inr (.inl present))))
    by_cases next : offset < 24
    · have present := lane 16 (by omega) (by omega)
      change ContainsByte (s.regs.rsp - 48#64 + 16#64) 8 loc at present
      rw [show s.regs.rsp - 48#64 + 16#64 = s.regs.rsp - 32#64 by bv_omega] at present
      exact .inr (.inr (.inr (.inl present)))
    by_cases next : offset < 32
    · have present := lane 24 (by omega) (by omega)
      change ContainsByte (s.regs.rsp - 48#64 + 24#64) 8 loc at present
      rw [show s.regs.rsp - 48#64 + 24#64 = s.regs.rsp - 24#64 by bv_omega] at present
      exact .inr (.inr (.inl present))
    by_cases next : offset < 40
    · have present := lane 32 (by omega) (by omega)
      change ContainsByte (s.regs.rsp - 48#64 + 32#64) 8 loc at present
      rw [show s.regs.rsp - 48#64 + 32#64 = s.regs.rsp - 16#64 by bv_omega] at present
      exact .inr (.inl present)
    · have present := lane 40 (by omega) (by omega)
      change ContainsByte (s.regs.rsp - 48#64 + 40#64) 8 loc at present
      rw [show s.regs.rsp - 48#64 + 40#64 = s.regs.rsp - 8#64 by bv_omega] at present
      exact .inl present
  simp only [WrittenBytes.append]
  rcases bank with h | h | h | h | h | h
  · exact .inl (written0 loc h)
  · exact .inr (.inl (written1 loc h))
  · exact .inr (.inr (.inl (written2 loc h)))
  · exact .inr (.inr (.inr (.inl (written3 loc h))))
  · exact .inr (.inr (.inr (.inr (.inl (written4 loc h)))))
  · exact .inr (.inr (.inr (.inr (.inr (written5 loc h)))))

end Snappy.CompressBlock.X86_64
