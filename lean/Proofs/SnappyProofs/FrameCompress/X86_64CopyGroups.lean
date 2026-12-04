import SnappyProofs.FrameCompress.X86_64CopyGates
import SnappyProofs.FrameCompress.X86_64Stream

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.CompressBlock.X86_64
  (ContainsByte loadWord load_eval incrementRegister incRegister_eval decrementTailState decrementTail_eval)
open Snappy.ReadLength.X86_64 (Access)

def copiedMemory (s : Cpu) (size : Size) : Mem :=
  s.mem.writeSize size s.regs.rbp (s.mem.readSize size s.regs.rsi)

structure CopiedGroup (base : Val) (before after : Cpu) (again : Nat) (size : Size) : Prop where
  pc : after.rip = atOffset base again
  live : after.ms = none
  memory : after.mem = copiedMemory before size
  source : after.regs.rsi = before.regs.rsi + BitVec.ofNat 64 size.bytes
  target : after.regs.rbp = before.regs.rbp + BitVec.ofNat 64 size.bytes
  remaining : after.regs.rax = before.regs.rax - BitVec.ofNat 64 size.bytes
  other : ∀ r : GPR, r ≠ .rsi → r ≠ .rbp → r ≠ .rax → r ≠ .rcx →
    after.regs.get r = before.regs.get r
  image : ImageLoaded base after.mem

private theorem goto_copy {s : Cpu} {base : Val} {again : Nat} (delta : Val)
    (live : s.ms = none) (target : canonical (atOffset base again) = true)
    (next : s.rip + 2#64 + delta = atOffset base again) :
    step ⟨.jmp (.rel delta), 2⟩ s = s.setRip (atOffset base again) := by
  have effect := direct_jump s delta 2 live (by change canonical (s.rip + 2#64 + delta) = true; rw [next]; exact target)
  change step ⟨.jmp (.rel delta), 2⟩ s = s.setRip (s.rip + 2#64 + delta) at effect
  rwa [next] at effect

def copy_word_trace (base src dst : Val) (kind : CopyKind) : List (List Access) :=
  [[⟨.fetch, atOffset base (kind.wordTop + 6), 3⟩, ⟨.read, src, 8⟩],
    [⟨.fetch, atOffset base (kind.wordTop + 9), 4⟩, ⟨.write, dst, 8⟩],
    [⟨.fetch, atOffset base (kind.wordTop + 13), 4⟩],
    [⟨.fetch, atOffset base (kind.wordTop + 17), 4⟩],
    [⟨.fetch, atOffset base (kind.wordTop + 21), 4⟩],
    [⟨.fetch, atOffset base (kind.wordTop + 25), 2⟩]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
theorem replay_copy_word {base : Val} {s : Cpu} (kind : CopyKind)
    (image : ImageLoaded base s.mem) (pc : s.rip = atOffset base (kind.wordTop + 6))
    (live : s.ms = none) (target : canonical (atOffset base kind.wordTop) = true)
    (away : ∀ i < 478, ¬ContainsByte s.regs.rbp 8 (base + BitVec.ofNat 64 i)) :
    ∃ finish, LocalPath base s finish (copy_word_trace base s.regs.rsi s.regs.rbp kind) ∧
      CopiedGroup base s finish kind.wordTop .q := by
  let a := loadWord s .rcx .rsi 0 3
  let b := storeWord a .q s.regs.rbp (s.mem.readSize .q s.regs.rsi) 4
  let c := binaryResult b .rsi (b.regs.rsi + 8#64) (Flags.add .q b.regs.rsi 8 b.flags) 4
  let d := binaryResult c .rbp (c.regs.rbp + 8#64) (Flags.add .q c.regs.rbp 8 c.flags) 4
  let e := subWord d .rax 8 4
  let finish := e.setRip (atOffset base kind.wordTop)
  have pcA : a.rip = atOffset base (kind.wordTop + 9) := by
    change s.rip + BitVec.ofNat 64 3 = _
    rw [pc, atOffset_add, Nat.add_assoc]
  have pcB : b.rip = atOffset base (kind.wordTop + 13) := by
    change a.rip + BitVec.ofNat 64 4 = _
    rw [pcA, atOffset_add, Nat.add_assoc]
  have pcC : c.rip = atOffset base (kind.wordTop + 17) := by
    change b.rip + BitVec.ofNat 64 4 = _
    rw [pcB, atOffset_add, Nat.add_assoc]
  have pcD : d.rip = atOffset base (kind.wordTop + 21) := by
    change c.rip + BitVec.ofNat 64 4 = _
    rw [pcC, atOffset_add, Nat.add_assoc]
  have pcE : e.rip = atOffset base (kind.wordTop + 25) := by
    change d.rip + BitVec.ofNat 64 4 = _
    rw [pcD, atOffset_add, Nat.add_assoc]
  have next : e.rip + 2#64 + (-27 : Val) = atOffset base kind.wordTop := by
    rw [pcE]
    unfold atOffset
    rw [BitVec.ofNat_add]
    bv_omega
  have changed : ImageLoaded base b.mem := ImageLoaded.after_store (size := .q) image away
  have opA : siteAt (kind.wordTop + 6) =
      some ⟨kind.wordTop + 6, [0x48,0x8b,0x0e], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩⟩ := by
    cases kind <;> decide +kernel
  have stepA := LocalPath.atInstruction (before := s) (after := a)
    opA image pc live (load_eval s .rcx .rsi 0 3 live) live
  have opB : siteAt (kind.wordTop + 9) =
      some ⟨kind.wordTop + 9, [0x48,0x89,0x4d,0], ⟨.mov .q (.mem {base := some .rbp}) (.reg .rcx), 4⟩⟩ := by
    cases kind <;> decide +kernel
  have stepB := LocalPath.atInstruction (before := a) (after := b)
    opB image pcA live (by have h := store_q a .rbp .rcx 0 4 live; simpa [a, b, loadWord, Regs.get, Regs.set] using h) live
  have opC : siteAt (kind.wordTop + 13) =
      some ⟨kind.wordTop + 13, [0x48,0x83,0xc6,8], ⟨.bin .add .q (.reg .rsi) (.imm 8), 4⟩⟩ := by
    cases kind <;> decide +kernel
  have stepC := LocalPath.atInstruction (before := b) (after := c)
    opC changed pcB live (add_immediate b .rsi 8 4 live) live
  have opD : siteAt (kind.wordTop + 17) =
      some ⟨kind.wordTop + 17, [0x48,0x83,0xc5,8], ⟨.bin .add .q (.reg .rbp) (.imm 8), 4⟩⟩ := by
    cases kind <;> decide +kernel
  have stepD := LocalPath.atInstruction (before := c) (after := d)
    opD changed pcC live (add_immediate c .rbp 8 4 live) live
  have opE : siteAt (kind.wordTop + 21) =
      some ⟨kind.wordTop + 21, [0x48,0x83,0xe8,8], ⟨.bin .sub .q (.reg .rax) (.imm 8), 4⟩⟩ := by
    cases kind <;> decide +kernel
  have stepE := LocalPath.atInstruction (before := d) (after := e)
    opE changed pcD live (sub_immediate d .rax 8 4 live) live
  have opF : siteAt (kind.wordTop + 25) =
      some ⟨kind.wordTop + 25, [0xeb,0xe5], ⟨.jmp (.rel (-27)), 2⟩⟩ := by
    cases kind <;> decide +kernel
  have stepF := LocalPath.atInstruction (before := e) (after := finish)
    opF changed pcE live (goto_copy (-27) live target next) live
  refine ⟨finish, ?_, ⟨rfl, live, rfl, rfl, rfl, rfl, ?_, changed⟩⟩
  · simp only [copy_word_trace]
    have src : s.regs.get .rsi = s.regs.rsi := rfl
    have dest : a.regs.get .rbp = s.regs.rbp := rfl
    simpa [observes, Snappy.ReadLength.X86_64.instrAccesses, Ea.addr, Ea.offset, Size.bytes,
      pc, pcA, pcB, pcC, pcD, pcE, src, dest] using
      stepA.append (stepB.append (stepC.append (stepD.append (stepE.append stepF))))
  · intro r hs hd hr hc
    cases r <;> first | contradiction | rfl

def copy_byte_trace (base src dst : Val) (kind : CopyKind) : List (List Access) :=
  [[⟨.fetch, atOffset base (kind.tailTop + 5), 3⟩, ⟨.read, src, 1⟩],
    [⟨.fetch, atOffset base (kind.tailTop + 8), 3⟩, ⟨.write, dst, 1⟩],
    [⟨.fetch, atOffset base (kind.tailTop + 11), 3⟩],
    [⟨.fetch, atOffset base (kind.tailTop + 14), 3⟩],
    [⟨.fetch, atOffset base (kind.tailTop + 17), 3⟩],
    [⟨.fetch, atOffset base (kind.tailTop + 20), 2⟩]]

set_option linter.unusedSimpArgs false in
private theorem load_copy_byte (s : Cpu) (live : s.ms = none) :
    step ⟨.movx .zero .d .b .rcx (.mem {base := some .rsi}), 3⟩ s =
      moveWord s .rcx (s.mem.readSize .b s.regs.rsi) 3 := by
  have truncate (v : BitVec 8) (size : Size) (wide : 8 ≤ size.bits) :
      Value.trunc size (v.zeroExtend 64) = v.zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i inside
    rw [Value.trunc_getLsbD, BitVec.getLsbD_setWidth]
    by_cases fits : i < size.bits
    · simp only [fits, decide_true, Bool.and_true]
    · have zero := BitVec.getLsbD_of_ge v i (by omega)
      simp [zero, fits]
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.readMem, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Value.zext, Mem.readSize, Mem.readN, Size.bytes, Value.writeView, Regs.get,
    moveWord, assign, truncate _ .d (by decide), truncate _ .b (by decide)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
theorem replay_copy_byte {base : Val} {s : Cpu} (kind : CopyKind)
    (image : ImageLoaded base s.mem) (pc : s.rip = atOffset base (kind.tailTop + 5))
    (live : s.ms = none) (target : canonical (atOffset base kind.tailTop) = true)
    (away : ∀ i < 478, ¬ContainsByte s.regs.rbp 1 (base + BitVec.ofNat 64 i)) :
    ∃ finish, LocalPath base s finish (copy_byte_trace base s.regs.rsi s.regs.rbp kind) ∧
      CopiedGroup base s finish kind.tailTop .b := by
  let a := moveWord s .rcx (s.mem.readSize .b s.regs.rsi) 3
  let b := storeWord a .b s.regs.rbp (s.mem.readSize .b s.regs.rsi) 3
  let c := incrementRegister b .rsi
  let d := incrementRegister c .rbp
  let e := decrementTailState d
  let finish := e.setRip (atOffset base kind.tailTop)
  have pcA : a.rip = atOffset base (kind.tailTop + 8) := by
    change s.rip + BitVec.ofNat 64 3 = _
    rw [pc, atOffset_add, Nat.add_assoc]
  have pcB : b.rip = atOffset base (kind.tailTop + 11) := by
    change a.rip + BitVec.ofNat 64 3 = _
    rw [pcA, atOffset_add, Nat.add_assoc]
  have pcC : c.rip = atOffset base (kind.tailTop + 14) := by
    change b.rip + BitVec.ofNat 64 3 = _
    rw [pcB, atOffset_add, Nat.add_assoc]
  have pcD : d.rip = atOffset base (kind.tailTop + 17) := by
    change c.rip + BitVec.ofNat 64 3 = _
    rw [pcC, atOffset_add, Nat.add_assoc]
  have pcE : e.rip = atOffset base (kind.tailTop + 20) := by
    change d.rip + BitVec.ofNat 64 3 = _
    rw [pcD, atOffset_add, Nat.add_assoc]
  have next : e.rip + 2#64 + (-22 : Val) = atOffset base kind.tailTop := by
    rw [pcE]
    unfold atOffset
    rw [BitVec.ofNat_add]
    bv_omega
  have changed : ImageLoaded base b.mem := ImageLoaded.after_store (size := .b) image away
  have opA : siteAt (kind.tailTop + 5) =
      some ⟨kind.tailTop + 5, [0x0f,0xb6,0x0e], ⟨.movx .zero .d .b .rcx (.mem {base := some .rsi}), 3⟩⟩ := by
    cases kind <;> decide +kernel
  have stepA := LocalPath.atInstruction (before := s) (after := a)
    opA image pc live (load_copy_byte s live) live
  have opB : siteAt (kind.tailTop + 8) =
      some ⟨kind.tailTop + 8, [0x88,0x4d,0], ⟨.mov .b (.mem {base := some .rbp}) (.reg .rcx), 3⟩⟩ := by
    cases kind <;> decide +kernel
  have stepB := LocalPath.atInstruction (before := a) (after := b)
    opB image pcA live (by have h := store_b a .rbp .rcx 3 live; simpa [a, b, moveWord, assign, Regs.get, Regs.set, storeWord, Mem.writeSize, Mem.writeN, Size.bytes] using h) live
  have opC : siteAt (kind.tailTop + 11) =
      some ⟨kind.tailTop + 11, [0x48,0xff,0xc6], ⟨.un .inc .q (.reg .rsi), 3⟩⟩ := by
    cases kind <;> decide +kernel
  have stepC := LocalPath.atInstruction (before := b) (after := c)
    opC changed pcB live (incRegister_eval b .rsi live) live
  have opD : siteAt (kind.tailTop + 14) =
      some ⟨kind.tailTop + 14, [0x48,0xff,0xc5], ⟨.un .inc .q (.reg .rbp), 3⟩⟩ := by
    cases kind <;> decide +kernel
  have stepD := LocalPath.atInstruction (before := c) (after := d)
    opD changed pcC live (incRegister_eval c .rbp live) live
  have opE : siteAt (kind.tailTop + 17) =
      some ⟨kind.tailTop + 17, [0x48,0xff,0xc8], ⟨.un .dec .q (.reg .rax), 3⟩⟩ := by
    cases kind <;> decide +kernel
  have stepE := LocalPath.atInstruction (before := d) (after := e)
    opE changed pcD live (decrementTail_eval d live) live
  have opF : siteAt (kind.tailTop + 20) =
      some ⟨kind.tailTop + 20, [0xeb,0xea], ⟨.jmp (.rel (-22)), 2⟩⟩ := by
    cases kind <;> decide +kernel
  have stepF := LocalPath.atInstruction (before := e) (after := finish)
    opF changed pcE live (goto_copy (-22) live target next) live
  refine ⟨finish, ?_, ⟨rfl, live, rfl, rfl, rfl, rfl, ?_, changed⟩⟩
  · simp only [copy_byte_trace]
    have src : s.regs.get .rsi = s.regs.rsi := rfl
    have dest : a.regs.get .rbp = s.regs.rbp := rfl
    simpa [observes, Snappy.ReadLength.X86_64.instrAccesses, Ea.addr, Ea.offset, Size.bytes,
      pc, pcA, pcB, pcC, pcD, pcE, src, dest] using
      stepA.append (stepB.append (stepC.append (stepD.append (stepE.append stepF))))
  · intro r hs hd hr hc
    cases r <;> first | contradiction | rfl

end Snappy.FrameCompress.X86_64
