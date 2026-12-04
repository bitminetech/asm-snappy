import SnappyProofs.CompressBlock.X86_64TableSizing

namespace Snappy.CompressBlock.X86_64

open X86

set_option maxHeartbeats 2500000

def hashWord (incoming : BitVec 32) (shift : Nat) : BitVec 32 :=
  (incoming * 0x1e35a7bd#32) >>> shift

theorem hashWord_bound (incoming : BitVec 32) {level : Nat} (fit : level ≤ 6) :
    (hashWord incoming (tableShift level)).toNat < tableCapacity level :=
  tableIndex_in_bounds _ fit

private theorem dwordNat (a : Val) : (Value.trunc .d a).toNat = a.toNat % 2 ^ 32 := by
  simp only [Value.trunc, BitVec.toNat_and, show Size.d.mask.toNat = 2 ^ 32 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]

/-- Signed IMUL truncates the product to the same low 32 bits as
the portable hash multiplier, for every incoming word. -/
theorem hashMultiply_low (a : Val) :
    (Value.imulPair .d a 0x1e35a7bd).1 =
      (BitVec.ofNat 32 a.toNat * 0x1e35a7bd#32).zeroExtend 64 := by
  let word : Nat := a.toNat % 4294967296
  let product : Int := Value.sval .d a * 506832829
  have longBound : 0 ≤ product % 18446744073709551616 := Int.emod_nonneg _ (by decide)
  have lowProduct : product % 4294967296 = ((word : Int) * 506832829) % 4294967296 := by
    unfold product Value.sval Value.uval
    rw [dwordNat]
    change (if Value.msb Size.d a then (word : Int) - 4294967296 else (word : Int)) * 506832829 %
      4294967296 = ((word : Int) * 506832829) % 4294967296
    split <;> omega
  have lowMod :
      ((product % 18446744073709551616).toNat % 4294967296) =
        (word * 506832829) % 4294967296 := by
    apply Int.ofNat_inj.mp
    rw [← Int.ofNat_mod_ofNat, Int.toNat_of_nonneg longBound]
    change product % 18446744073709551616 % (4294967296 : Int) = _
    rw [Int.emod_emod_of_dvd _ (by decide : (4294967296 : Int) ∣ 18446744073709551616), lowProduct]
    rfl
  unfold Value.imulPair
  have immediate : Value.sval .d 0x1e35a7bd = 506832829 := by decide +kernel
  rw [immediate]
  change BitVec.ofNat 64 ((product % 18446744073709551616).toNat % 4294967296) = _
  rw [lowMod]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : word * 506832829 % 4294967296 < 2 ^ 64),
    BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), BitVec.toNat_mul]
  rfl

def multiplyInstr : Instr := ⟨.imulr .d .rax (.reg .rax) (some 0x1e35a7bd), 6⟩
def shiftInstr : Instr := ⟨.shift .shr .d (.reg .rax) .cl, 2⟩

set_option linter.unusedSimpArgs false in
theorem multiply_effect (s : Cpu) (live : s.ms = none) :
    let t := step multiplyInstr s
    t.regs = s.regs.set .rax ((BitVec.ofNat 32 s.regs.rax.toNat * 0x1e35a7bd#32).zeroExtend 64) ∧
      t.mem = s.mem ∧ t.ms = none ∧ t.rip = s.rip + 6#64 := by
  have imm : Value.trunc .d 0x1e35a7bd = 0x1e35a7bd := by decide +kernel
  have sameTruncate (a : Val) : (BitVec.ofNat 32 (Value.trunc .d a).toNat) = BitVec.ofNat 32 a.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [dwordNat, BitVec.toNat_ofNat, Nat.mod_mod, BitVec.toNat_ofNat]
  have narrow (v : BitVec 32) : Value.trunc .d (v.zeroExtend 64) = v.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [dwordNat, Nat.mod_eq_of_lt]
    rw [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
    exact v.isLt
  have encodable : imulrEncodable .d = true := by decide
  have unlock : (Op.imulr .d .rax (.reg .rax) (some 0x1e35a7bd)).lockIllegal = false := rfl
  simp only [multiplyInstr, step, Cpu.stopped, live, Option.isSome_none, unlock, encodable,
    Bool.not_true, Bool.false_eq_true, ite_false, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Cpu.setFlags, Cpu.undefBit, Regs.get, Regs.set, Value.writeView, imm]
  simp only [hashMultiply_low, sameTruncate, narrow, live, and_self]

set_option linter.unusedSimpArgs false in
theorem shift_effect (s : Cpu) (live : s.ms = none) (count : s.regs.rcx.toNat < 32)
    (v : BitVec 32) (payload : s.regs.rax = v.zeroExtend 64) :
    let t := step shiftInstr s
    t.regs = s.regs.set .rax ((v >>> s.regs.rcx.toNat).zeroExtend 64) ∧
      t.mem = s.mem ∧ t.ms = none ∧ t.rip = s.rip + 2#64 := by
  have raw : (Value.trunc .b s.regs.rcx).toNat = s.regs.rcx.toNat := by
    simp only [Value.trunc, BitVec.toNat_and, show Size.b.mask.toNat = 2 ^ 8 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : s.regs.rcx.toNat < 2 ^ 8)]
  have takeCount : Flags.shiftCount .d ((Value.trunc .b s.regs.rcx).setWidth 8) = s.regs.rcx.toNat := by
    simp only [Flags.shiftCount, BitVec.toNat_setWidth, raw, Nat.mod_eq_of_lt count,
      Nat.mod_eq_of_lt (by omega : s.regs.rcx.toNat < 2 ^ 8)]
  have small (w : BitVec 32) : Value.trunc .d (w.zeroExtend 64) = w.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [dwordNat, Nat.mod_eq_of_lt]
    rw [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
    exact w.isLt
  have shiftSame : v.zeroExtend 64 >>> s.regs.rcx.toNat =
      (v >>> s.regs.rcx.toNat).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
  have unlock : (Op.shift .shr .d (.reg .rax) .cl).lockIllegal = false := rfl
  simp only [shiftInstr, step, Cpu.stopped, live, Option.isSome_none, unlock, Bool.false_eq_true,
    ite_false, Cpu.readOperand, Cpu.getReg, Regs.get]
  simp only [takeCount, payload, small, shiftSame]
  split <;> simp [Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Regs.set, Value.writeView, small, live]
  all_goals rw [shiftSame]; exact small _

theorem multiply_witness (s : Cpu) (live : s.ms = none) :
    ∃ mid, step multiplyInstr s = mid ∧
      mid.regs = s.regs.set .rax ((BitVec.ofNat 32 s.regs.rax.toNat * 0x1e35a7bd#32).zeroExtend 64) ∧
      mid.mem = s.mem ∧ mid.ms = none ∧ mid.rip = s.rip + 6#64 :=
  ⟨_, rfl, multiply_effect s live⟩

theorem shift_witness (s : Cpu) (live : s.ms = none) (count : s.regs.rcx.toNat < 32)
    (data : BitVec 32) (value : s.regs.rax = data.zeroExtend 64) :
    ∃ final, step shiftInstr s = final ∧
      final.regs = s.regs.set .rax ((data >>> s.regs.rcx.toNat).zeroExtend 64) ∧
      final.mem = s.mem ∧ final.ms = none ∧ final.rip = s.rip + 2#64 :=
  ⟨_, rfl, shift_effect s live count data value⟩

end Snappy.CompressBlock.X86_64
