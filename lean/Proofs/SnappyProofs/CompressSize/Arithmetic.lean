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

end Snappy.CompressSize
