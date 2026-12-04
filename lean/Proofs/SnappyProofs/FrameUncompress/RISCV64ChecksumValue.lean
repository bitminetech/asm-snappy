import SnappyProofs.FrameUncompress.RISCV64ChecksumWord
import EthLib.Base.Proofs.ByteOrder

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar EthLib.Base.ByteOrder

set_option maxRecDepth 55000 in
theorem checksumWordValue (a b c d : UInt8) :
    (checksumWord a b c d).toNat = ofLE #v[a, b, c, d] := by
  have lo : a.toNat < 2 ^ 8 := a.toBitVec.isLt
  have loMid : b.toNat < 2 ^ 8 := b.toBitVec.isLt
  have hiMid : c.toNat < 2 ^ 8 := c.toBitVec.isLt
  have hi : d.toNat < 2 ^ 8 := d.toBitVec.isLt
  have first : a.toNat ||| b.toNat * 2 ^ 8 = b.toNat * 2 ^ 8 + a.toNat := by
    rw [Nat.or_comm, Nat.mul_comm b.toNat]
    exact (Nat.two_pow_add_eq_or_of_lt lo b.toNat).symm
  have bound16 : b.toNat * 2 ^ 8 + a.toNat < 2 ^ 16 := by omega
  have second : b.toNat * 2 ^ 8 + a.toNat ||| c.toNat * 2 ^ 16 =
      c.toNat * 2 ^ 16 + (b.toNat * 2 ^ 8 + a.toNat) := by
    rw [Nat.or_comm, Nat.mul_comm c.toNat]
    exact (Nat.two_pow_add_eq_or_of_lt bound16 c.toNat).symm
  have bound24 : c.toNat * 2 ^ 16 + (b.toNat * 2 ^ 8 + a.toNat) < 2 ^ 24 := by omega
  have third : c.toNat * 2 ^ 16 + (b.toNat * 2 ^ 8 + a.toNat) ||| d.toNat * 2 ^ 24 =
      d.toNat * 2 ^ 24 + (c.toNat * 2 ^ 16 + (b.toNat * 2 ^ 8 + a.toNat)) := by
    rw [Nat.or_comm, Nat.mul_comm d.toNat]
    exact (Nat.two_pow_add_eq_or_of_lt bound24 d.toNat).symm
  unfold checksumWord
  rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_or,
    BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft]
  simp only [laneWordNat, Nat.shiftLeft_eq]
  have smallShift (byte : UInt8) (shift : Nat) (bound : shift ≤ 24) : byte.toNat * 2 ^ shift < 2 ^ 64 := by
    have byteBound : byte.toNat < 2 ^ 8 := byte.toBitVec.isLt
    have positive : 0 < (2 : Nat) ^ shift := Nat.two_pow_pos _
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right byteBound positive) (by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.mod_eq_of_lt (smallShift b 8 (by decide)), Nat.mod_eq_of_lt (smallShift c 16 (by decide)),
    Nat.mod_eq_of_lt (smallShift d 24 (by decide)), first, second, third, ofLE_eq_foldr]
  change d.toNat * 16777216 + (c.toNat * 65536 + (b.toNat * 256 + a.toNat)) =
    a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat))
  omega

end Snappy.FrameUncompress.RISCV64
