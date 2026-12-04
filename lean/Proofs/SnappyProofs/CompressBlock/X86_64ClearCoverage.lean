import SnappyProofs.CompressBlock.X86_64ClearTable

namespace Snappy.CompressBlock.X86_64

open X86

theorem clearTrace_writes (base cursor : Val) (rows : Nat) {address : Val}
    (inside : ContainsByte cursor (8 * rows) address) :
    WrittenBytes (clearTrace base cursor rows) address := by
  induction rows generalizing cursor with
  | zero =>
    obtain ⟨i, hi, _⟩ := inside
    exact (Nat.not_lt_zero _ hi).elim
  | succ rows ih =>
    obtain ⟨i, hi, hit⟩ := inside
    rw [clearTrace, WrittenBytes.append]
    by_cases first : i < 8
    · exact .inl ⟨cursor, 8, by simp [clearRowTrace], ⟨i, first, hit⟩⟩
    · apply Or.inr
      apply ih
      refine ⟨i - 8, by omega, ?_⟩
      rw [hit]
      change _ = cursor + BitVec.ofNat 64 8 + BitVec.ofNat 64 (i - 8)
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_sub_of_le (by omega : 8 ≤ i)]

end Snappy.CompressBlock.X86_64
