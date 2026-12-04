import Std.Tactic.BVDecide

namespace Snappy.CompressSize

/-- The documented result fits in the ABI's writable u64 for every accepted input. -/
theorem size_fits_u64 {count : Nat} (accepted : count < 2 ^ 32) :
    24 + 32 + count + count / 6 < 2 ^ 64 := by
  omega

/-- The size calculation performed by all three instruction streams has no wrap. -/
theorem machine_size (count : BitVec 64) (accepted : count.toNat < 2 ^ 32) :
    (count / 6 + count + 56).toNat = 24 + 32 + count.toNat + count.toNat / 6 := by
  simp only [BitVec.toNat_add, BitVec.toNat_udiv]
  change ((count.toNat / 6 + count.toNat) % 2 ^ 64 + 56) % 2 ^ 64 = _
  rw [Nat.mod_eq_of_lt (by omega : count.toNat / 6 + count.toNat < 2 ^ 64)]
  rw [Nat.mod_eq_of_lt (by omega : count.toNat / 6 + count.toNat + 56 < 2 ^ 64)]
  omega

/-- Fixed-shift reciprocal sequence shared by the three ISA cores. -/
def divSixShiftAdd (count : BitVec 64) : BitVec 64 :=
  let pair := count + (count <<< 2)
  let byte := pair + (pair <<< 4)
  let half := byte + (byte <<< 8)
  let word := half + (half <<< 16)
  (count + (word <<< 1)) >>> 34

private theorem reciprocal_floor (n : Nat) (bound : n < 2 ^ 32) :
    n * 2863311531 / 2 ^ 34 = n / 6 := by
  omega

theorem divSixShiftAdd_correct (count : BitVec 64) (bound : count.toNat < 2 ^ 32) :
    divSixShiftAdd count = count / 6 := by
  have pair : (count + (count <<< 2)).toNat = count.toNat * 5 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft]
    simp only [Nat.shiftLeft_eq, Nat.reducePow, Nat.add_mod_mod]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  let pairVal := count + (count <<< 2)
  let byteVal := pairVal + (pairVal <<< 4)
  have byte : byteVal.toNat = count.toNat * 85 := by
    change (pairVal + (pairVal <<< 4)).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft]
    change (pairVal.toNat + (pairVal.toNat <<< 4) % 2 ^ 64) % 2 ^ 64 = _
    have pairNat : pairVal.toNat = count.toNat * 5 := pair
    rw [pairNat]
    simp only [Nat.shiftLeft_eq, Nat.reducePow, Nat.add_mod_mod]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  let halfVal := byteVal + (byteVal <<< 8)
  have half : halfVal.toNat = count.toNat * 21845 := by
    change (byteVal + (byteVal <<< 8)).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, byte]
    simp only [Nat.shiftLeft_eq, Nat.reducePow, Nat.add_mod_mod]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  let wordVal := halfVal + (halfVal <<< 16)
  have word : wordVal.toNat = count.toNat * 1431655765 := by
    change (halfVal + (halfVal <<< 16)).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, half]
    simp only [Nat.shiftLeft_eq, Nat.reducePow, Nat.add_mod_mod]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have product : (count + (wordVal <<< 1)).toNat = count.toNat * 2863311531 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, word]
    simp only [Nat.shiftLeft_eq, Nat.reducePow, Nat.add_mod_mod]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  apply BitVec.eq_of_toNat_eq
  change ((count + (wordVal <<< 1)) >>> 34).toNat = (count / 6).toNat
  rw [BitVec.toNat_ushiftRight, product, BitVec.toNat_udiv]
  rw [Nat.shiftRight_eq_div_pow]
  exact reciprocal_floor count.toNat bound

end Snappy.CompressSize
