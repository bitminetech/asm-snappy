import SnappyProofs.CompressBlock.X86_64SaveStack

namespace Snappy.CompressBlock.X86_64

open X86

def DescriptorReadByte (span cursor : Val) (address : Val) : Prop :=
  ContainsByte span 16 address ∨ ContainsByte cursor 8 address

def subtractStack (s : Cpu) : Cpu :=
  { s with
    regs := s.regs.set .rsp (s.regs.rsp - 8)
    flags := Flags.sub .q s.regs.rsp 8 s.flags
    rip := s.rip + 4 }

def spillCursor (s : Cpu) : Cpu :=
  { s with
    mem := s.mem.writeSize .q s.regs.rsp s.regs.rdx
    rip := s.rip + 4 }

def loadWord (s : Cpu) (dest base : GPR) (offset : Val) (length : Nat) : Cpu :=
  { s with
    regs := s.regs.set dest (s.mem.readSize .q (s.regs.get base + offset))
    rip := s.rip + BitVec.ofNat 64 length }

set_option linter.unusedSimpArgs false in
private theorem subtract_eval (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ s = subtractStack s := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get, Flags.subResult,
    Value.trunc_q, Value.writeView, subtractStack]

set_option linter.unusedSimpArgs false in
private theorem spill_eval (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdx), 4⟩ s = spillCursor s := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset, Value.trunc_q,
    spillCursor]

set_option linter.unusedSimpArgs false in
theorem load_eval (s : Cpu) (dest base : GPR) (offset : Val) (length : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg dest) (.mem {base := some base, disp := offset}), length⟩ s =
      loadWord s dest base offset length := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.readMem, Cpu.setRip, Ea.addr, Ea.offset,
    Value.trunc_q, Value.writeView, loadWord]

private theorem prefix_op {s t : Cpu} {base : Val} {site : Site}
    (located : siteAt site.offset = some site) (load : ImageLoaded base s.mem)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) (within : site.offset < 2 ^ 64)
    (running : s.ms = none) (finished : t.ms = none) (exec : step site.instruction s = t)
    (nonret : site.instruction.op ≠ .ret) :
    Prefix base s t 1 (site.observation s t) :=
  Prefix.one ⟨fetched_at located load pc within, exec, running, finished⟩ nonret

private theorem read_word_frame {m : Mem} {readAt writeAt value : Val}
    (apart : ∀ i < 8, ¬ ContainsByte writeAt 8 (readAt + BitVec.ofNat 64 i)) :
    (m.writeSize .q writeAt value).readSize .q readAt = m.readSize .q readAt := by
  apply Mem.readN_congr
  intro i hi
  exact preserve_read_outside_writeN m writeAt _ value 8 (apart i hi)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
/-- After the six pushes the linked prologue reserves its spill slot,
stores the cursor pointer, and loads the two input descriptor words
and the initial output cursor. -/
theorem load_input {s : Cpu} {base stack : Val}
    (image : ImageLoaded base s.mem) (separate : StackCodeSeparate base stack)
    (live : s.ms = none) (pc : s.rip = base + 10#64) (sp : s.regs.rsp = stack - 48#64)
    (span : ∀ i < 8, ¬ContainsByte (stack - 56#64) 8 (s.regs.rdi + BitVec.ofNat 64 i))
    (count : ∀ i < 8, ¬ContainsByte (stack - 56#64) 8 (s.regs.rdi + 8#64 + BitVec.ofNat 64 i))
    (cursor : ∀ i < 8, ¬ContainsByte (stack - 56#64) 8 (s.regs.rdx + BitVec.ofNat 64 i)) :
    ∃ finish trace, Prefix base s finish 5 trace ∧ ImageLoaded base finish.mem ∧
      finish.rip = base + 28#64 ∧ finish.ms = none ∧ finish.regs.rsp = stack - 56#64 ∧
      finish.mem = s.mem.writeSize .q (stack - 56#64) s.regs.rdx ∧
      finish.regs.r8 = s.mem.readSize .q s.regs.rdi ∧
      finish.regs.r9 = s.mem.readSize .q (s.regs.rdi + 8#64) ∧
      finish.regs.r10 = s.mem.readSize .q s.regs.rdx ∧ finish.regs.rsi = s.regs.rsi ∧
      DataTrace (DescriptorReadByte s.regs.rdi s.regs.rdx) (SavedStackByte stack) trace ∧
      (∀ loc, ContainsByte (stack - 56#64) 8 loc → WrittenBytes trace loc) := by
  let adjusted := subtractStack s
  let spilled := spillCursor adjusted
  let source := loadWord spilled .r8 .rdi 0 3
  let length := loadWord source .r9 .rdi 8 4
  let finish := loadWord length .r10 .rdx 0 3
  have sp' : adjusted.regs.rsp = stack - 56#64 := by
    change s.regs.rsp - 8#64 = _
    rw [sp]
    bv_omega
  have wrote : spilled.mem = s.mem.writeSize .q (stack - 56#64) s.regs.rdx := by
    change s.mem.writeSize .q adjusted.regs.rsp s.regs.rdx = _
    rw [sp']
  have afterImage : ImageLoaded base spilled.mem := by
    rw [wrote]
    apply image_after_word_of_extent image
    intro offset within ⟨i, hi, hit⟩
    exact separate offset within 6 (by decide) i hi hit
  have pcAdjust : adjusted.rip = base + 14#64 := by
    change s.rip + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have pcSpill : spilled.rip = base + 18#64 := by
    change adjusted.rip + 4#64 = _
    rw [pcAdjust, BitVec.add_assoc]
    rfl
  have pcSource : source.rip = base + 21#64 := by
    change spilled.rip + 3#64 = _
    rw [pcSpill, BitVec.add_assoc]
    rfl
  have pcLength : length.rip = base + 25#64 := by
    change source.rip + 4#64 = _
    rw [pcSource, BitVec.add_assoc]
    rfl
  have pcFinish : finish.rip = base + 28#64 := by
    change length.rip + 3#64 = _
    rw [pcLength, BitVec.add_assoc]
    rfl
  let site0 : Site := ⟨10, [0x48, 0x83, 0xec, 0x08], ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩⟩
  have i0 : siteAt site0.offset = some site0 := by decide +kernel
  let site1 : Site := ⟨14, [0x48, 0x89, 0x14, 0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdx), 4⟩⟩
  have i1 : siteAt site1.offset = some site1 := by decide +kernel
  let site2 : Site := ⟨18, [0x4c, 0x8b, 0x07], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi}), 3⟩⟩
  have i2 : siteAt site2.offset = some site2 := by decide +kernel
  let site3 : Site := ⟨21, [0x4c, 0x8b, 0x4f, 0x08], ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 8}), 4⟩⟩
  have i3 : siteAt site3.offset = some site3 := by decide +kernel
  let site4 : Site := ⟨25, [0x4c, 0x8b, 0x12], ⟨.mov .q (.reg .r10) (.mem {base := some .rdx}), 3⟩⟩
  have i4 : siteAt site4.offset = some site4 := by decide +kernel
  have p0 := prefix_op (s := s) (t := adjusted) (site := site0) i0 image pc (by decide) live live (subtract_eval s live) (by intro h; cases h)
  have p1 := prefix_op (s := adjusted) (t := spilled) (site := site1) i1 image pcAdjust (by decide) live live (spill_eval adjusted live) (by intro h; cases h)
  have p2 := prefix_op (s := spilled) (t := source) (site := site2) i2 afterImage pcSpill (by decide) live live (load_eval spilled .r8 .rdi 0 3 live) (by intro h; cases h)
  have p3 := prefix_op (s := source) (t := length) (site := site3) i3 afterImage pcSource (by decide) live live (load_eval source .r9 .rdi 8 4 live) (by intro h; cases h)
  have p4 := prefix_op (s := length) (t := finish) (site := site4) i4 afterImage pcLength (by decide) live live (load_eval length .r10 .rdx 0 3 live) (by intro h; cases h)
  refine ⟨finish, _, p0.append (p1.append (p2.append (p3.append p4))), afterImage, pcFinish, live, sp', wrote, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · change spilled.mem.readSize .q (s.regs.rdi + 0#64) = _
    rw [BitVec.add_zero, wrote]
    exact read_word_frame span
  · change spilled.mem.readSize .q (s.regs.rdi + 8#64) = _
    rw [wrote]
    exact read_word_frame count
  · change spilled.mem.readSize .q (s.regs.rdx + 0#64) = _
    rw [BitVec.add_zero, wrote]
    exact read_word_frame cursor
  · apply DataTrace.append
    · exact DataTrace.observation (DataTrace.empty _ _)
    apply DataTrace.append
    · apply DataTrace.observation
      apply DataTrace.single
      intro i hi
      simp only [Ea.addr, Ea.offset, Regs.get, Bool.false_eq_true, ↓reduceIte]
      change SavedStackByte stack (adjusted.regs.rsp + 0#64 + 0#64 + BitVec.ofNat 64 i)
      rw [sp', BitVec.add_zero, BitVec.add_zero]
      exact ⟨i, by change i < 8 at hi; omega, rfl⟩
    apply DataTrace.append
    · apply DataTrace.observation
      apply DataTrace.single
      intro i hi
      simp only [Ea.addr, Ea.offset, Regs.get, Bool.false_eq_true, ↓reduceIte]
      change DescriptorReadByte s.regs.rdi s.regs.rdx (s.regs.rdi + 0#64 + 0#64 + BitVec.ofNat 64 i)
      rw [BitVec.add_zero, BitVec.add_zero]
      exact .inl ⟨i, by change i < 8 at hi; omega, rfl⟩
    apply DataTrace.append
    · apply DataTrace.observation
      apply DataTrace.single
      intro i hi
      simp only [Ea.addr, Ea.offset, Regs.get, Bool.false_eq_true, ↓reduceIte]
      change DescriptorReadByte s.regs.rdi s.regs.rdx (s.regs.rdi + 0#64 + 8#64 + BitVec.ofNat 64 i)
      rw [BitVec.add_zero]
      apply Or.inl
      refine ⟨8 + i, by change i < 8 at hi; omega, ?_⟩
      rw [← BitVec.ofNat_add_ofNat, BitVec.add_assoc]
    · apply DataTrace.observation
      apply DataTrace.single
      intro i hi
      simp only [Ea.addr, Ea.offset, Regs.get, Bool.false_eq_true, ↓reduceIte]
      change DescriptorReadByte s.regs.rdi s.regs.rdx (s.regs.rdx + 0#64 + 0#64 + BitVec.ofNat 64 i)
      rw [BitVec.add_zero, BitVec.add_zero]
      exact .inr ⟨i, hi, rfl⟩
  · intro loc wroteHere
    apply WrittenBytes.append.mpr
    apply Or.inr
    apply WrittenBytes.append.mpr
    apply Or.inl
    have memory : Access.write (stack - 56#64) 8 ∈ site1.observation adjusted spilled := by
      unfold Site.observation Site.dataAccesses
      simp only [site1, readOperandAccess, List.nil_append, List.cons_append, List.mem_cons,
        Access.write.injEq, Size.bytes, Ea.addr, Ea.offset, Regs.get, Bool.false_eq_true, ↓reduceIte]
      have addr : stack - 56#64 = adjusted.regs.rsp + 0#64 + 0#64 := by
        rw [sp', BitVec.add_zero, BitVec.add_zero]
      exact .inr (.inl ⟨addr, trivial⟩)
    exact ⟨_, _, memory, wroteHere⟩

end Snappy.CompressBlock.X86_64
