import SnappyProofs.CompressBlock.X86_64SourceOps

namespace Snappy.CompressBlock.X86_64

open X86

private theorem widthMask (size : Size) : size.mask.toNat = 2 ^ size.bits - 1 := by
  cases size <;> decide

theorem truncateNat (size : Size) (a : Val) : (Value.trunc size a).toNat = a.toNat % 2 ^ size.bits := by
  simp only [Value.trunc, BitVec.toNat_and, widthMask, Nat.and_two_pow_sub_one_eq_mod]

theorem compareWidth_eq (a b : Val) (size : Size) :
    Value.trunc size (a - b) = 0 ↔ Value.trunc size a = Value.trunc size b := by
  simp only [BitVec.toNat_eq, truncateNat, BitVec.toNat_sub]
  change (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 % 2 ^ size.bits = 0 ↔
    a.toNat % 2 ^ size.bits = b.toNat % 2 ^ size.bits
  have divisor : 2 ^ size.bits ∣ 2 ^ 64 := by cases size <;> decide
  rw [Nat.mod_mod_of_dvd _ divisor]
  have aFit := a.isLt
  have bFit := b.isLt
  cases size
  all_goals
    simp only [Size.bits]
    omega

theorem sourceCompared_zf (s : Cpu) (size : Size) (index : GPR) :
    (sourceCompared s size index).flags.zf =
      decide (Value.trunc size s.regs.rax = Value.trunc size (sourceWord s size index)) := by
  simp only [sourceCompared, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero,
    Value.trunc_trunc]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq, compareWidth_eq, Value.trunc_trunc]

end Snappy.CompressBlock.X86_64
