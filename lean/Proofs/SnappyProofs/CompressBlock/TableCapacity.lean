import Std

namespace Snappy.CompressBlock

/-- The table holds a power of two between 256 and 16384. Its current
entry count and hash right shift share a single exponent. -/
def tableCapacity (level : Nat) : Nat := 2 ^ (8 + level)
def tableShift (level : Nat) : Nat := 24 - level

theorem tableCapacity_start : tableCapacity 0 = 256 := rfl

theorem tableCapacity_succ (k : Nat) : tableCapacity (k + 1) = tableCapacity k * 2 := by
  rw [tableCapacity, tableCapacity, ← Nat.add_assoc, Nat.pow_succ]

theorem tableCapacity_bounds {k : Nat} (fits : k ≤ 6) :
    256 ≤ tableCapacity k ∧ tableCapacity k ≤ 16384 := by
  unfold tableCapacity
  refine ⟨?_, ?_⟩
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ 8 + k by omega)
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 + k ≤ 14 by omega)

theorem tableCapacity_cap : tableCapacity 6 = 16384 := rfl

theorem tableIndex_in_bounds (word : BitVec 32) {k : Nat} (fits : k ≤ 6) :
    (word >>> tableShift k).toNat < tableCapacity k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
  have exponent : (8 + k) + tableShift k = 32 := by unfold tableShift; omega
  rw [tableCapacity, ← Nat.pow_add, exponent]
  exact word.isLt

end Snappy.CompressBlock
