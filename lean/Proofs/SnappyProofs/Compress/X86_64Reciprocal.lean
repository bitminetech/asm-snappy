import SnappyProofs.Compress.X86_64Image

namespace Snappy.Compress.X86_64

open X86

theorem reciprocal (count : Val) (fits : count.toNat < 2 ^ 32) :
    ((2863311531#64 * count) >>> (34 : Nat)) = count / 6 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_udiv]
  change ((2863311531 * count.toNat) % 2 ^ 64) >>> 34 = count.toNat / 6
  rw [Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  omega

private theorem imulLow (count : Val) (fits : count.toNat < 2 ^ 32) :
    (Value.imulPair .q 2863311531#64 count).1 = 2863311531#64 * count := by
  have sign : Value.msb .q count = false := Nat.testBit_lt_two_pow (by omega : count.toNat < 2 ^ 63)
  have positive : Value.sval .q count = count.toNat := by
    simp [Value.sval, Value.uval, Value.trunc_q, sign]
  unfold Value.imulPair
  rw [show Value.sval .q 2863311531#64 = 2863311531 by decide +kernel, positive]
  change BitVec.ofNat 64 ((((2863311531 : Int) * (count.toNat : Int)) % 2 ^ 128).toNat % 2 ^ 64) = _
  have reduced : ((2863311531 : Int) * (count.toNat : Int)) % 2 ^ 128 =
      (2863311531 : Int) * (count.toNat : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [reduced]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_mod, BitVec.toNat_mul]
  change ((2863311531 : Int) * (count.toNat : Int)).toNat % 2 ^ 64 =
    (2863311531 * count.toNat) % 2 ^ 64
  rw [Int.toNat_mul (by decide : (0 : Int) ≤ 2863311531) (Int.natCast_nonneg _)]
  simp

theorem move_reciprocal (s : Cpu) (live : s.ms = none) :
    let t := step ⟨.mov .d (.reg .rax) (.imm 0xffffffffaaaaaaab#64), 5⟩ s
    t.regs = s.regs.set .rax 2863311531 ∧ t.mem = s.mem ∧ t.ms = none ∧ t.rip = s.rip + 5 := by
  have immediate : Value.trunc .d 0xffffffffaaaaaaab#64 = 2863311531#64 := by decide +kernel
  have reg : Value.writeView .d s.regs.rax 2863311531#64 = 2863311531#64 := by
    simp [Value.writeView, Value.trunc, show (2863311531#64 &&& Size.d.mask) = 2863311531 by decide]
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, immediate, reg]

theorem multiply_reciprocal (s : Cpu) (live : s.ms = none) (loaded : s.regs.rax = 2863311531#64)
    (fits : s.regs.r12.toNat < 2 ^ 32) :
    let t := step ⟨.imulr .q .rax (.reg .r12) none, 4⟩ s
    t.regs = s.regs.set .rax (2863311531 * s.regs.r12) ∧
    t.mem = s.mem ∧ t.ms = none ∧ t.rip = s.rip + 4 := by
  have encodable : imulrEncodable .q = true := by decide
  simp [step, Cpu.stopped, live, Op.lockIllegal, encodable, Cpu.readOperand, Cpu.getReg,
    Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.get, Value.writeView, Value.trunc_q,
    loaded, imulLow _ fits]

theorem shift_reciprocal (s : Cpu) (live : s.ms = none) :
    let t := step ⟨.shift .shr .q (.reg .rax) (.imm8 34), 4⟩ s
    t.regs = s.regs.set .rax (s.regs.rax >>> (34 : Nat)) ∧
    t.mem = s.mem ∧ t.ms = none ∧ t.rip = s.rip + 4 := by
  have amount : Flags.shiftCount .q 34#8 = 34 := by decide +kernel
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
    Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.get, Value.writeView, Value.trunc_q, amount]

end Snappy.Compress.X86_64
