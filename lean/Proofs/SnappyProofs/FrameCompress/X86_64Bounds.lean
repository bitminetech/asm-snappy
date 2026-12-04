import SnappyProofs.FrameCompress.X86_64Entry

namespace Snappy.FrameCompress.X86_64

open X86

def roundedChunks (count : Val) : Val := (count + 65535#64) >>> 16

def needed (count : Val) : Val := count + roundedChunks count * 8#64 + 10#64

theorem needed_toNat (count : Val) (fits : count.toNat ≤ 2 ^ 47) :
    (needed count).toNat = SnappyReference.frameBound count.toNat := by
  have round : (count + 65535#64).toNat = count.toNat + 65535 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change count.toNat + 65535 < 2 ^ 64; omega)
  have chunks : (roundedChunks count).toNat = (count.toNat + 65535) / 65536 := by
    rw [roundedChunks, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, round]
  have overhead : (roundedChunks count * 8#64).toNat = (count.toNat + 65535) / 65536 * 8 := by
    rw [BitVec.toNat_mul, chunks]
    exact Nat.mod_eq_of_lt (by change (count.toNat + 65535) / 65536 * 8 < 2 ^ 64; omega)
  have wrap : count.toNat + (count.toNat + 65535) / 65536 * 8 < 2 ^ 64 := by omega
  unfold needed
  rw [BitVec.toNat_add, BitVec.toNat_add, overhead, Nat.mod_eq_of_lt wrap]
  change (count.toNat + (count.toNat + 65535) / 65536 * 8 + 10) % 2 ^ 64 =
    10 + count.toNat + 8 * ((count.toNat + 65536 - 1) / 65536)
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem capacity_refused (capacity required : Val) :
    (capacity.toNat < 24 ∨ (capacity - 24#64).toNat < required.toNat ∧ 24 ≤ capacity.toNat) ↔
      capacity.toNat < 24 + required.toNat := by
  by_cases small : capacity.toNat < 24
  · omega
  · rw [BitVec.toNat_sub_of_le (by exact Nat.le_of_not_gt small)]
    change capacity.toNat < 24 ∨ capacity.toNat - 24 < required.toNat ∧ 24 ≤ capacity.toNat ↔ _
    omega

end Snappy.FrameCompress.X86_64
