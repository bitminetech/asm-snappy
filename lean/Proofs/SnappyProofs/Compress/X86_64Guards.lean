import SnappyProofs.Compress.X86_64Headers
import SnappyProofs.Compress.X86_64Sizing

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access Site readOperandAccess)

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

theorem compare_borrow (s : Cpu) (left right : Val) :
    (Flags.sub .q left right s.flags).cf = decide (left.toNat < right.toNat) := by
  simp only [Flags.sub, Flags.subCF, Value.uval, Value.trunc_q]

theorem compare_zero (s : Cpu) (left right : Val) :
    (Flags.sub .q left right s.flags).zf = decide (left = right) := by
  rw [Bool.eq_iff_iff]
  simp only [Flags.sub, Flags.fromResult, Flags.subResult, Value.trunc_q, Value.isZero, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro diff
    bv_omega
  · intro same
    simp [same]

theorem compare_above (s : Cpu) (left right : Val) :
    Cc.a.eval (Flags.sub .q left right s.flags) = decide (right.toNat < left.toNat) := by
  rw [Bool.eq_iff_iff]
  simp only [Cc.eval, compare_borrow, compare_zero, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_eq]
  omega

theorem jump_if (s : Cpu) (condition : Cc) (delta : Val) (length : Nat)
    (live : s.ms = none) (target : canonical (s.rip + BitVec.ofNat 64 length + delta) = true) :
    step ⟨.jcc condition delta, length⟩ s =
      s.setRip (if condition.eval s.flags then s.rip + BitVec.ofNat 64 length + delta
        else s.rip + BitVec.ofNat 64 length) := by
  cases flag : condition.eval s.flags <;>
    simp [step, Cpu.stopped, live, Op.lockIllegal, flag, Cpu.setRipChecked, Cpu.setRip, target]

def cmpWord (s : Cpu) (lhs rhs : Val) (len : Nat) : Cpu :=
  { s with flags := Flags.sub .q lhs rhs s.flags, rip := s.rip + BitVec.ofNat 64 len }

theorem compare_regs (s : Cpu) (left right : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg left) (.reg right), len⟩ s =
      cmpWord s (s.regs.get left) (s.regs.get right) len := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Value.trunc_q, cmpWord]

theorem compare_mem_imm (s : Cpu) (address : GPR) (n : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.mem {base := some address}) (.imm n), len⟩ s =
      cmpWord s (s.mem.readSize .q (s.regs.get address)) n len := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.readMem, Cpu.setRip, Cpu.setFlags, Ea.addr, Ea.offset, Value.trunc_q, cmpWord]

theorem literal32 (s : Cpu) (destination : GPR) (value : Val) (length : Nat) (live : s.ms = none) :
    step ⟨.mov .d (.reg destination) (.imm value), length⟩ s =
      assign s destination (value &&& Size.d.mask) length := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.trunc, Value.writeView, BitVec.and_assoc, assign]

private theorem forward {before base : Val} {atOff len : Nat}
    (pc : before = base + BitVec.ofNat 64 atOff) :
    before + BitVec.ofNat 64 len = base + BitVec.ofNat 64 (atOff + len) := by
  rw [pc, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem replay_length_gate {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + 32#64)
    (safe : canonical (base + 243#64) = true) :
    ∃ t trace, Path base s t 3 trace ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = s.regs.set .rax 0xffffffff#64 ∧
      t.rip = (if 2 ^ 32 ≤ s.regs.r12.toNat then base + 243#64 else base + 46#64) ∧
      trace = [.fetch (base + 32#64) 5, .retire (base + 37#64),
        .fetch (base + 37#64) 3, .retire (base + 40#64), .fetch (base + 40#64) 6, .retire t.rip] := by
  let a := assign s .rax 0xffffffff#64 5
  let b := cmpWord a a.regs.r12 a.regs.rax 3
  let t := b.setRip (if 2 ^ 32 ≤ s.regs.r12.toNat then base + 243#64 else base + 46#64)
  have apc : a.rip = base + 37#64 := forward (atOff := 32) (len := 5) pc
  have bpc : b.rip = base + 40#64 := forward (atOff := 37) (len := 3) apc
  have fall : b.rip + 6#64 = base + 46#64 := forward (atOff := 40) (len := 6) bpc
  have dest : b.rip + 6#64 + 197#64 = base + 243#64 := by rw [fall, BitVec.add_assoc]; rfl
  have check : Cc.a.eval b.flags = decide (2 ^ 32 ≤ s.regs.r12.toNat) := by
    rw [show b.flags = Flags.sub .q a.regs.r12 a.regs.rax a.flags by rfl, compare_above]
    change decide (4294967295 < s.regs.r12.toNat) = _
    congr 1
  have iA : siteAt 32 = some ⟨32, [0xb8, 0xff, 0xff, 0xff, 0xff],
      ⟨.mov .d (.reg .rax) (.imm 0xffffffffffffffff#64), 5⟩⟩ := by decide +kernel
  have iB : siteAt 37 = some ⟨37, [0x49, 0x39, 0xc4],
      ⟨.bin .cmp .q (.reg .r12) (.reg .rax), 3⟩⟩ := by decide +kernel
  have iC : siteAt 40 = some ⟨40, [0x0f, 0x87, 0xc5, 0, 0, 0], ⟨.jcc .a 197#64, 6⟩⟩ := by decide +kernel
  have p := Path.atInstruction (after := a) iA image pc live (literal32 s .rax _ 5 live) live
  have q := Path.atInstruction (before := a) (after := b) iB image apc live (compare_regs a .r12 .rax 3 live) live
  have jump : step ⟨.jcc .a 197#64, 6⟩ b = t := by
    rw [jump_if b .a 197#64 6 live (by change canonical (b.rip + 6#64 + 197#64) = true; rw [dest]; exact safe)]
    change b.setRip (if Cc.a.eval b.flags then b.rip + 6#64 + 197#64 else b.rip + 6#64) = t
    rw [dest, fall, check]
    simp [t]
  have r := Path.atInstruction (before := b) (after := t) iC image bpc live jump live
  refine ⟨t, _, p.append (q.append r), live, rfl, rfl, rfl, ?_⟩
  simp [wrapperObservation, Site.observation, Site.dataAccesses, readOperandAccess, pc, apc, bpc]

theorem replay_scratch_gate {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + 46#64) (safe : canonical (base + 236#64) = true) :
    ∃ t trace, Path base s t 2 trace ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs ∧
      t.rip = (if (s.mem.readSize .q s.regs.r13).toNat < 32776 then base + 236#64 else base + 60#64) ∧
      trace = [.fetch (base + 46#64) 8, .read s.regs.r13 8, .retire (base + 54#64),
        .fetch (base + 54#64) 6, .retire t.rip] := by
  let a := cmpWord s (s.mem.readSize .q s.regs.r13) 32776#64 8
  let t := a.setRip (if (s.mem.readSize .q s.regs.r13).toNat < 32776 then base + 236#64 else base + 60#64)
  have apc : a.rip = base + 54#64 := forward (atOff := 46) (len := 8) pc
  have fall : a.rip + 6#64 = base + 60#64 := forward (atOff := 54) (len := 6) apc
  have dest : a.rip + 6#64 + 176#64 = base + 236#64 := by rw [fall, BitVec.add_assoc]; rfl
  have check : Cc.b.eval a.flags = decide ((s.mem.readSize .q s.regs.r13).toNat < 32776) :=
    compare_borrow s (s.mem.readSize .q s.regs.r13) 32776#64
  have iA : siteAt 46 = some ⟨46, [0x49, 0x81, 0x7d, 0, 8, 0x80, 0, 0],
      ⟨.bin .cmp .q (.mem {base := some .r13}) (.imm 32776#64), 8⟩⟩ := by decide +kernel
  have iB : siteAt 54 = some ⟨54, [0x0f, 0x82, 0xb0, 0, 0, 0], ⟨.jcc .b 176#64, 6⟩⟩ := by decide +kernel
  have p := Path.atInstruction (after := a) iA image pc live (compare_mem_imm s .r13 _ 8 live) live
  have jump : step ⟨.jcc .b 176#64, 6⟩ a = t := by
    rw [jump_if a .b 176#64 6 live (by change canonical (a.rip + 6#64 + 176#64) = true; rw [dest]; exact safe)]
    change a.setRip (if Cc.b.eval a.flags then a.rip + 6#64 + 176#64 else a.rip + 6#64) = t
    rw [dest, fall, check]
    simp [t]
  have q := Path.atInstruction (before := a) (after := t) iB image apc live jump live
  refine ⟨t, _, p.append q, live, rfl, rfl, rfl, ?_⟩
  simp [wrapperObservation, Site.observation, Site.dataAccesses, readOperandAccess, pc, apc,
    Ea.addr, Ea.offset, Regs.get]

end Snappy.Compress.X86_64
