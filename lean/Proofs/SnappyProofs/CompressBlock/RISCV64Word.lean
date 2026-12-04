import SnappyProofs.RISCV64Scalar

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar

set_option linter.unusedSimpArgs false

private theorem lowWord (x : Addr) : Sail.BitVec.extractLsb x 31 0 = x.setWidth 32 := by
  simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.setWidth_eq_extractLsb']

private theorem signedLowWord (x y : BitVec 32) :
    BitVec.ofInt 32 (x.toInt * y.toInt) = x * y := by
  rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

/-- MULW multiplies modulo 2^32 and sign-extends the resulting word. -/
theorem execute_MULW_exact (m : RegisterMachine) (s : CPU) (regs : RegistersAgree m s)
    (dst x y : Reg) :
    (execute_MULW (.Regidx y) (.Regidx x) (.Regidx dst)).run m =
      .ok (.Retire_Success ()) (writeGpr m dst (((s.reg x).setWidth 32 * (s.reg y).setWidth 32).signExtend 64)) := by
  have truncated (z : Int) : to_bits_truncate (l := 32) z = BitVec.ofInt 32 z := by
    apply BitVec.eq_of_toNat_eq
    change ((z % 8589934592).toNat >>> 0) % 4294967296 = (z % 4294967296).toNat
    rw [Nat.shiftRight_zero]
    have modNonneg := Int.emod_nonneg z (by decide : (8589934592 : Int) ≠ 0)
    have narrowed := Int.toNat_emod modNonneg (by decide : (0 : Int) ≤ 4294967296)
    change ((z % 8589934592) % 4294967296).toNat = (z % 8589934592).toNat % 4294967296 at narrowed
    rw [← narrowed, Int.emod_emod_of_dvd z (by decide : (4294967296 : Int) ∣ 8589934592)]
  simp only [execute_MULW, run_bind, run_map, run_pure, run_readGpr _ _ regs, run_writeGpr,
    RETIRE_SUCCESS, lowWord, sign_extend, Sail.BitVec.signExtend, truncated, signedLowWord]

/-- SRLW shifts the low word by a five-bit count, then sign-extends. -/
theorem execute_SRLW_exact (m : RegisterMachine) (s : CPU) (regs : RegistersAgree m s)
    (dst x y : Reg) :
    (execute_RTYPEW (.Regidx y) (.Regidx x) (.Regidx dst) .SRLW).run m =
      .ok (.Retire_Success ())
        (writeGpr m dst (((s.reg x).setWidth 32 >>> ((s.reg y).setWidth 5).toNat).signExtend 64)) := by
  simp [execute_RTYPEW, run_bind, run_map, run_pure, run_readGpr _ _ regs, run_writeGpr,
    RETIRE_SUCCESS, lowWord, sign_extend, Sail.BitVec.signExtend, Sail.shift_bits_right,
    Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.setWidth_eq_extractLsb']

end Snappy.CompressBlock.RISCV64
