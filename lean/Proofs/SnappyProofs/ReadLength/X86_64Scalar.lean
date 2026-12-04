import SnappyProofs.ReadLength.X86_64Decode
import Init.Data.BitVec.Bitblast

namespace Snappy.ReadLength.X86_64
open X86

@[simp] private theorem truncZero : Value.trunc .d 0#64 = 0#64 := by decide +kernel

def entered (s : Cpu) : Cpu :=
  step (zeroReg .r9 3) (step (zeroReg .rcx 2) (step (zeroReg .r8 3)
    (step loadCount (step loadPointer s))))

/-- The five entry instructions load the span record, clear the decoder's
working registers, and preserve memory. Oracle and flags are unconstrained. -/
theorem enter_effect (s : Cpu) (running : s.ms = none) :
    let after := entered s
    after.regs.rdx = s.mem.readSize .q s.regs.rdi ∧
    after.regs.r10 = s.mem.readSize .q (s.regs.rdi + 8#64) ∧
    after.regs.r8 = 0 ∧ after.regs.rcx = 0 ∧ after.regs.r9 = 0 ∧
    after.regs.rsi = s.regs.rsi ∧ after.regs.rsp = s.regs.rsp ∧
    after.rip = s.rip + 15#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [entered, loadCount, loadPointer, zeroReg, mem, step, Cpu.stopped, Op.lockIllegal, running,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Value.writeView, Flags.logic,
    Regs.get, Regs.set, Ea.addr, Ea.offset, BitVec.add_assoc]

def checked (s : Cpu) : Cpu := step ⟨.jcc .ae 53, 2⟩ (step (cmpReg .q .r9 .r10 3) s)

/-- CMP/JAE compares the consumed-byte count and the trusted span length as
unsigned 64-bit words. The byte load is reachable only inside the span. -/
theorem bounds_effect (s : Cpu) (running : s.ms = none)
    (canonicalError : canonical (s.rip + 58#64) = true) :
    let after := checked s
    after.rip = (if s.regs.r9.toNat < s.regs.r10.toNat then s.rip + 5#64 else s.rip + 58#64) ∧
      after.regs = s.regs ∧ after.mem = s.mem ∧ after.ms = none := by
  by_cases inside : s.regs.r9.toNat < s.regs.r10.toNat
  <;> simp [checked, cmpReg, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked,
    Cc.eval, Flags.sub, Flags.subCF, Value.uval, Regs.get, BitVec.add_assoc, inside,
    canonicalError]

/-- MOVZX reads exactly one byte at the cursor, and clears the high bits of
RAX before the fifth-byte and continuation tests. -/
theorem byte_effect (s : Cpu) (running : s.ms = none) :
    let after := step loadByte s
    after.regs = { s.regs with rax := (s.mem.read (s.regs.rdx + s.regs.r9)).setWidth 64 } ∧
      after.rip = s.rip + 5#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [loadByte, step, Cpu.stopped, Op.lockIllegal, running, Cpu.readOperand,
    Cpu.setReg, Cpu.setRip, Value.writeView, Value.zext, Regs.get, Regs.set, Ea.addr, Ea.offset,
    Scale.toVal, Cpu.readMem, Mem.readSize, Mem.readN, Value.trunc, Size.mask]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  let b := (s.mem.read (s.regs.rdx + s.regs.r9)).toNat
  change b &&& (2 ^ 8 - 1) &&& (2 ^ 32 - 1) = b
  have bounded : b < 2 ^ 8 := (s.mem.read (s.regs.rdx + s.regs.r9)).isLt
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt bounded, Nat.mod_eq_of_lt (by omega)]


private theorem truncate32 {value : Val} (small : value.toNat < 2 ^ 32) :
    Value.trunc .d value = value := by
  apply BitVec.eq_of_toNat_eq
  change (value &&& 0xffffffff#64).toNat = value.toNat
  rw [BitVec.toNat_and]
  change value.toNat &&& (2 ^ 32 - 1) = value.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt small]

private theorem truncate64 (v : Val) : Value.trunc .q v = v := by
  change v &&& BitVec.allOnes 64 = v
  exact BitVec.and_allOnes

private theorem zero_cmp32 (x y : Val) (xb : x.toNat < 2 ^ 32) (yb : y.toNat < 2 ^ 32)
    (flags : Flags) :
    Cc.ne.eval (Flags.sub .d x y flags) = decide (x ≠ y) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult]
  have truncated : Value.trunc .d (Value.trunc .d (x - y)) = Value.trunc .d (x - y) := by
    simp [Value.trunc, BitVec.and_assoc]
  have normal : Value.trunc .d (x - y) = 0 ↔ x = y := by
    rw [BitVec.toNat_eq, BitVec.toNat_eq]
    simp only [Value.trunc, Size.mask, BitVec.toNat_and, BitVec.toNat_sub]
    change ((2 ^ 64 - y.toNat + x.toNat) % 2 ^ 64) &&& (2 ^ 32 - 1) = 0 ↔ x.toNat = y.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
    omega
  rw [truncated]
  by_cases eq : x = y
  · rw [normal.mpr eq]
    simp [eq]
  · have nonzero : Value.trunc .d (x - y) ≠ 0#64 := fun h => eq (normal.mp h)
    simp [nonzero, eq]

private theorem carry_cmp32 (x y : Val) (xb : x.toNat < 2 ^ 32) (yb : y.toNat < 2 ^ 32)
    (flags : Flags) :
    (Flags.sub .d x y flags).cf = decide (x.toNat < y.toNat) := by
  simp [Flags.sub, Flags.subCF, Value.uval, truncate32 xb, truncate32 yb]

def bumped (s : Cpu) : Cpu := step increment s

/-- The increment updates the cursor before checking the fifth payload
group. It does not touch the byte or the length accumulator. -/
theorem increment_effect (s : Cpu) (running : s.ms = none) :
    let after := bumped s
    after.rip = s.rip + 3#64 ∧ after.regs = { s.regs with r9 := s.regs.r9 + 1#64 } ∧
      after.mem = s.mem ∧ after.ms = none := by
  simp [bumped, increment, step, Cpu.stopped, Op.lockIllegal, running, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get,
    Regs.set, Flags.addResult]

def checkFifth (s : Cpu) : Cpu :=
  step ⟨.jcc .ne 5, 2⟩ (step (cmpExpected .rcx 28 3) s)

theorem check_fifth (s : Cpu) (running : s.ms = none)
    (bounded : s.regs.rcx.toNat < 2 ^ 32) (target : canonical (s.rip + 10#64) = true) :
    let after := checkFifth s
    after.rip = (if s.regs.rcx = 28#64 then s.rip + 5#64 else s.rip + 10#64) ∧
      after.regs = s.regs ∧ after.mem = s.mem ∧ after.ms = none := by
  have branch := zero_cmp32 s.regs.rcx 28#64 bounded (by decide) s.flags
  simp [checkFifth, cmpExpected, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked,
    Regs.get, BitVec.add_assoc, truncate32 bounded, branch,
    target, show Value.trunc .d 28#64 = 28#64 by decide +kernel]
  split <;> simp_all

def checkOverflow (s : Cpu) : Cpu :=
  step ⟨.jcc .ae 35, 2⟩ (step (cmpExpected .rax 16 3) s)

theorem check_overflow (s : Cpu) (running : s.ms = none)
    (bounded : s.regs.rax.toNat < 2 ^ 32) (target : canonical (s.rip + 40#64) = true) :
    let after := checkOverflow s
    after.rip = (if s.regs.rax.toNat < 16 then s.rip + 5#64 else s.rip + 40#64) ∧
      after.regs = s.regs ∧ after.mem = s.mem ∧ after.ms = none := by
  have flag := carry_cmp32 s.regs.rax 16#64 bounded (by decide) s.flags
  simp [checkOverflow, cmpExpected, step, Cpu.stopped, Op.lockIllegal, running,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Cpu.setRipChecked, Regs.get, BitVec.add_assoc, truncate32 bounded, Cc.eval,
    flag, target,
    show Value.trunc .d 16#64 = 16#64 by decide +kernel]
  split <;> simp_all

def checkContinue (s : Cpu) : Cpu :=
  step ⟨.jcc .b 5, 2⟩ (step (cmpExpected .rax 128 5) s)

theorem check_continue (s : Cpu) (running : s.ms = none)
    (bounded : s.regs.rax.toNat < 2 ^ 32) (target : canonical (s.rip + 12#64) = true) :
    let after := checkContinue s
    after.rip = (if s.regs.rax.toNat < 128 then s.rip + 12#64 else s.rip + 7#64) ∧
      after.regs = s.regs ∧ after.mem = s.mem ∧ after.ms = none := by
  have flag := carry_cmp32 s.regs.rax 128#64 bounded (by decide) s.flags
  simp [checkContinue, cmpExpected, step, Cpu.stopped, Op.lockIllegal, running,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Cpu.setRipChecked, Regs.get, BitVec.add_assoc, truncate32 bounded, Cc.eval,
    flag, target,
    show Value.trunc .d 128#64 = 128#64 by decide +kernel]
  split <;> simp_all



def maskPart (s : Cpu) : Cpu := step maskPayload (step copyPayload s)

theorem mask_effect (s : Cpu) (running : s.ms = none)
    (byte : s.regs.rax.toNat < 256) :
    let after := maskPart s
    after.regs.r11 = s.regs.rax &&& 0x7f#64 ∧ after.regs.r8 = s.regs.r8 ∧
      after.regs.rcx = s.regs.rcx ∧ after.regs.rax = s.regs.rax ∧
      after.regs.r9 = s.regs.r9 ∧ after.regs.rsi = s.regs.rsi ∧ after.regs.rsp = s.regs.rsp ∧
      after.regs.rdx = s.regs.rdx ∧ after.regs.r10 = s.regs.r10 ∧
      after.rip = s.rip + 7#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  have limited : (s.regs.rax &&& 0x7f#64).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_and]
    change s.regs.rax.toNat &&& (2 ^ 7 - 1) < 2 ^ 32
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp [maskPart, copyPayload, maskPayload, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit, Value.writeView, Regs.get, Regs.set, BitVec.add_assoc,
    truncate32 (show s.regs.rax.toNat < 2 ^ 32 by omega), truncate32 limited,
    show Value.trunc .d 127#64 = 127#64 by decide +kernel]

private theorem shift_count (count : Val) (small : count.toNat < 64) :
    Flags.shiftCount .q ((Value.trunc .b count).setWidth 8) = count.toNat := by
  simp only [Flags.shiftCount, BitVec.toNat_setWidth, Value.trunc, Size.mask, BitVec.toNat_and]
  change ((count.toNat &&& (2 ^ 8 - 1)) % 2 ^ 8) % 64 = count.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : count.toNat < 2 ^ 8),
    Nat.mod_eq_of_lt small]

theorem variable_shift (s : Cpu) (running : s.ms = none)
    (small : s.regs.rcx.toNat < 64) :
    let after := step shiftPayload s
    after.regs.r11 = s.regs.r11 <<< s.regs.rcx.toNat ∧ after.regs.r8 = s.regs.r8 ∧
      after.regs.rcx = s.regs.rcx ∧ after.regs.rax = s.regs.rax ∧
      after.regs.r9 = s.regs.r9 ∧ after.regs.rsi = s.regs.rsi ∧ after.regs.rsp = s.regs.rsp ∧
      after.regs.rdx = s.regs.rdx ∧ after.regs.r10 = s.regs.r10 ∧
      after.rip = s.rip + 3#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  by_cases zero : s.regs.rcx.toNat = 0
  <;> simp [shiftPayload, step, Cpu.stopped, Op.lockIllegal, running, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Value.writeView, Regs.get, Regs.set, shift_count _ small, zero]

theorem merge_effect (s : Cpu) (running : s.ms = none) :
    let after := step mergePayload s
    after.regs.r8 = s.regs.r8 ||| s.regs.r11 ∧ after.regs.rcx = s.regs.rcx ∧
      after.regs.rax = s.regs.rax ∧ after.regs.r9 = s.regs.r9 ∧
      after.regs.rsi = s.regs.rsi ∧ after.regs.rsp = s.regs.rsp ∧
      after.regs.rdx = s.regs.rdx ∧ after.regs.r10 = s.regs.r10 ∧
      after.rip = s.rip + 3#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [mergePayload, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.get, Regs.set]

def accumulate (s : Cpu) : Cpu :=
  step mergePayload (step shiftPayload (maskPart s))

/-- The copy/mask/shift/OR sequence implements one exact accumulation of a
seven-bit little-endian group. It is independent of undefined-flag draws. -/
theorem accumulate_effect (s : Cpu) (running : s.ms = none)
    (byte : s.regs.rax.toNat < 256) (shift : s.regs.rcx.toNat < 64) :
    let after := accumulate s
    after.regs.r8 = s.regs.r8 ||| ((s.regs.rax &&& 0x7f#64) <<< s.regs.rcx.toNat) ∧
      after.regs.rcx = s.regs.rcx ∧ after.regs.rax = s.regs.rax ∧
      after.regs.r9 = s.regs.r9 ∧ after.regs.rsi = s.regs.rsi ∧ after.regs.rsp = s.regs.rsp ∧
      after.regs.rdx = s.regs.rdx ∧ after.regs.r10 = s.regs.r10 ∧
      after.rip = s.rip + 13#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  obtain ⟨masked, acc1, shift1, byte1, cursor1, out1, sp1, source1, total1, pc1, mem1, live1⟩ :=
    mask_effect s running byte
  obtain ⟨placed, acc2, shift2, byte2, cursor2, out2, sp2, source2, total2, pc2, mem2, live2⟩ :=
    variable_shift (maskPart s) live1 (by rw [shift1]; exact shift)
  obtain ⟨merged, shift3, byte3, cursor3, out3, sp3, source3, total3, pc3, mem3, live3⟩ :=
    merge_effect (step shiftPayload (maskPart s)) live2
  refine ⟨by unfold accumulate; rw [merged, acc2, acc1, placed, masked, shift1],
    shift3.trans (shift2.trans shift1), byte3.trans (byte2.trans byte1),
    cursor3.trans (cursor2.trans cursor1), out3.trans (out2.trans out1),
    sp3.trans (sp2.trans sp1), source3.trans (source2.trans source1),
    total3.trans (total2.trans total1), ?_, mem3.trans (mem2.trans mem1), live3⟩
  change (step mergePayload (step shiftPayload (maskPart s))).rip = _
  rw [pc3, pc2, pc1, BitVec.add_assoc, BitVec.add_assoc]
  rfl



def shiftMore (s : Cpu) : Cpu := step ⟨.jmp (.rel (-48)), 2⟩ (step advanceShift s)

theorem back_edge (s : Cpu) (running : s.ms = none) (small : s.regs.rcx.toNat < 57)
    (valid : canonical (s.rip + (-43#64)) = true) :
    let after := shiftMore s
    after.rip = s.rip + (-43#64) ∧ after.regs = { s.regs with rcx := s.regs.rcx + 7#64 } ∧
      after.mem = s.mem ∧ after.ms = none := by
  have advanced : (s.regs.rcx + 7#64).toNat < 2 ^ 32 := by
    change (s.regs.rcx.toNat + 7) % (2 ^ 64) < 2 ^ 32
    omega
  have canonicalBranch : canonical (s.rip + 18446744073709551573#64) = true := valid
  simp [shiftMore, advanceShift, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Cpu.setRipChecked, Regs.get, Regs.set, Value.writeView, Flags.addResult,
    BitVec.add_assoc, truncate32 (show s.regs.rcx.toNat < 2 ^ 32 by omega), truncate32 advanced,
    show Value.trunc .d 7#64 = 7#64 by decide +kernel, canonicalBranch]

def writePair (s : Cpu) : Cpu :=
  step ⟨.mov .q (mem .rsi 8) (.reg .r9), 4⟩ (step ⟨.mov .q (mem .rsi) (.reg .r8), 3⟩ s)

theorem publish_effect (s : Cpu) (running : s.ms = none) :
    let after := writePair s
    after.mem = (s.mem.writeSize .q s.regs.rsi s.regs.r8).writeSize .q
      (s.regs.rsi + 8#64) s.regs.r9 ∧
    after.regs = s.regs ∧ after.rip = s.rip + 7#64 ∧ after.ms = none := by
  simp [writePair, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.writeMem,
    Cpu.setRip, Regs.get, Ea.addr, Ea.offset, mem, BitVec.add_assoc]

theorem return_effect (s : Cpu) (running : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    let after := step ⟨.ret, 1⟩ s
    after.rip = s.mem.readSize .q s.regs.rsp ∧ after.regs.rsp = s.regs.rsp + 8#64 ∧
      after.regs.rax = s.regs.rax ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readMem, Cpu.setReg, Regs.get,
    Regs.set, target]

end Snappy.ReadLength.X86_64
