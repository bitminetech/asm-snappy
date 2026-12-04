import SnappyProofs.UncompressBlock.X86_64Entry

namespace Snappy.UncompressBlock.X86_64

open X86

set_option linter.unusedSimpArgs false in
theorem compare_q (state : Cpu) (left right : GPR) (size : Nat) (running : state.ms = none) :
    step ⟨.bin .cmp .q (.reg left) (.reg right), size⟩ state =
      { state with
        flags := Flags.sub .q (state.regs.get left) (state.regs.get right) state.flags
        rip := state.rip + BitVec.ofNat 64 size } := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, Operand.isMem, wellFormed2,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc_q]

theorem compare_q_borrow (left right : Val) (flags : Flags) :
    (Flags.sub .q left right flags).cf = decide (left.toNat < right.toNat) := by
  simp only [Flags.sub, Flags.subCF, Value.uval, Value.trunc_q]

set_option linter.unusedSimpArgs false in
theorem branch (state : Cpu) (condition : Cc) (displacement : Val) (length : Nat)
    (running : state.ms = none)
    (target : canonical (state.rip + BitVec.ofNat 64 length + displacement) = true) :
    step ⟨.jcc condition displacement, length⟩ state =
      { state with rip := if condition.eval state.flags then
          state.rip + BitVec.ofNat 64 length + displacement else state.rip + BitVec.ofNat 64 length } := by
  cases selected : condition.eval state.flags <;>
    simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip, selected, target]

theorem compare_zero (a b : Val) (flags : Flags) :
    (Flags.sub .q a b flags).zf = decide (a = b) := by
  simp only [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro zero
    have right := congrArg (· + b) zero
    rw [BitVec.sub_add_cancel] at right
    change a = 0#64 + b at right
    rw [BitVec.zero_add] at right
    exact right
  · rintro rfl
    exact BitVec.sub_self _

theorem trunc_nat (size : Size) (value : Val) :
    (Value.trunc size value).toNat = value.toNat % 2 ^ size.bits := by
  have mask : size.mask.toNat = 2 ^ size.bits - 1 := by cases size <;> decide
  rw [Value.trunc, BitVec.toNat_and, mask, Nat.and_two_pow_sub_one_eq_mod]

theorem trunc_small (size : Size) (value : Val) (fit : value.toNat < 2 ^ size.bits) :
    Value.trunc size value = value := by
  apply BitVec.eq_of_toNat_eq
  rw [trunc_nat, Nat.mod_eq_of_lt fit]

private theorem zeroExtend_byte_nat (tag : BitVec 8) : (tag.zeroExtend 64).toNat = tag.toNat := by
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by have := tag.isLt; omega)

private theorem byte_trunc (tag : BitVec 8) :
    Value.trunc .b (tag.zeroExtend 64) = tag.zeroExtend 64 :=
  trunc_small _ _ (by rw [zeroExtend_byte_nat]; exact tag.isLt)

private theorem dword_byte_trunc (tag : BitVec 8) :
    Value.trunc .d (tag.zeroExtend 64) = tag.zeroExtend 64 :=
  trunc_small _ _ (by have range := tag.isLt; simp only [zeroExtend_byte_nat, Size.bits]; omega)

set_option linter.unusedSimpArgs false in
theorem load_byte (state : Cpu) (dst src : GPR) (length : Nat) (running : state.ms = none) :
    step ⟨.movx .zero .d .b dst (.mem {base := some src}), length⟩ state =
      { state with
        regs := state.regs.set dst ((state.mem.read (state.regs.get src)).zeroExtend 64)
        rip := state.rip + BitVec.ofNat 64 length } := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand, Cpu.setReg, Cpu.setRip, Cpu.readMem,
    Ea.addr, Ea.offset, Value.zext, Mem.readSize, Mem.readN, Size.bytes, Value.writeView, byte_trunc, dword_byte_trunc]

set_option linter.unusedSimpArgs false in
theorem increment (state : Cpu) (register : GPR) (length : Nat) (running : state.ms = none) :
    step ⟨.un .inc .q (.reg register), length⟩ state =
      { state with
        regs := state.regs.set register (state.regs.get register + 1)
        flags := Flags.inc .q (state.regs.get register) state.flags
        rip := state.rip + BitVec.ofNat 64 length } := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Flags.addResult, Value.trunc_q]

private theorem tag_mask (tag : BitVec 8) :
    tag.zeroExtend 64 &&& 3#64 = BitVec.ofNat 64 (tag.toNat % 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, zeroExtend_byte_nat, BitVec.toNat_ofNat]
  change tag.toNat &&& 3 = tag.toNat % 4 % 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega), show tag.toNat &&& 3 = tag.toNat % 4 from
    Nat.and_two_pow_sub_one_eq_mod _ 2]

private theorem mask_trunc (tag : BitVec 8) :
    Value.trunc .b (tag.zeroExtend 64 &&& 3#64) = tag.zeroExtend 64 &&& 3#64 := by
  rw [tag_mask]
  apply trunc_small
  simp only [Size.bits, BitVec.toNat_ofNat]
  omega

private theorem test_three_zero (tag : BitVec 8) (flags : Flags) (undef : Bool) :
    (Flags.logic .b (tag.zeroExtend 64 &&& 3#64) undef flags).zf = decide (tag.toNat % 4 = 0) := by
  unfold Flags.logic Flags.fromResult Value.isZero
  rw [mask_trunc, tag_mask]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rfl

set_option linter.unusedSimpArgs false in
theorem test_tag (state : Cpu) (tag : BitVec 8) (length : Nat) (running : state.ms = none)
    (value : state.regs.rax = tag.zeroExtend 64) :
    let result := step ⟨.bin .test .b (.reg .rax) (.imm 3), length⟩ state
    result.flags.zf = decide (tag.toNat % 4 = 0) ∧ result.rip = state.rip + BitVec.ofNat 64 length ∧
      result.regs = state.regs ∧ result.mem = state.mem ∧ result.ms = none := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, Operand.isMem, wellFormed2, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.get, value, byte_trunc,
    show Value.trunc .b 3#64 = 3#64 from rfl, mask_trunc, test_three_zero]

theorem code_address {initial : CallState} (entry : CallEntry initial) {offset : Nat}
    (inside : offset < 385) :
    canonical (initial.cpu.rip + BitVec.ofNat 64 offset) = true :=
  entry.codeExtent.2 _ ⟨offset, inside, rfl⟩

theorem address_nat (address : Val) (offset : Nat) (extent : address.toNat + offset < 2 ^ 64) :
    (address + BitVec.ofNat 64 offset).toNat = address.toNat + offset := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64), Nat.mod_eq_of_lt extent]

end Snappy.UncompressBlock.X86_64
