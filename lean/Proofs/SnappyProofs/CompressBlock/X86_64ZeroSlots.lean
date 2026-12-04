import SnappyProofs.CompressBlock.X86_64ClearTable

namespace Snappy.CompressBlock.X86_64

open X86

private theorem addOffset (base : Val) (i j : Nat) :
    base + BitVec.ofNat 64 i + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

private theorem distinctOffsets (base : Val) {i j : Nat} (iFit : i < 2 ^ 64)
    (jFit : j < 2 ^ 64) (different : i ≠ j) :
    base + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
  intro eq
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp eq)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt iFit, Nat.mod_eq_of_lt jFit] at same
  exact different same

private theorem read_written_zero (m : Mem) (start : Val) {n i : Nat}
    (finite : n ≤ 2 ^ 64) (inside : i < n) :
    (m.writeN start 0 n).read (start + BitVec.ofNat 64 i) = 0 := by
  induction n generalizing m start i with
  | zero => omega
  | succ n ih =>
    rw [Mem.writeN]
    have shift : (0 : Val) >>> (8 : Nat) = 0 := by decide
    rw [shift]
    cases i with
    | zero =>
      have outside : ¬ContainsByte (start + 1) n (start + BitVec.ofNat 64 0) := by
        rintro ⟨j, h, eq⟩
        change _ = start + BitVec.ofNat 64 1 + BitVec.ofNat 64 j at eq
        rw [addOffset] at eq
        exact distinctOffsets start (by decide) (by omega) (by omega : 0 ≠ 1 + j) eq
      rw [preserve_read_outside_writeN _ _ _ _ _ outside]
      simp
    | succ i =>
      have addr : start + BitVec.ofNat 64 (i + 1) = start + 1#64 + BitVec.ofNat 64 i := by
        rw [Nat.add_comm i 1]
        exact (addOffset start 1 i).symm
      rw [addr]
      exact ih _ _ (by omega) (by omega)

theorem zeroWords_frame (m : Mem) (base location : Val) (rows : Nat)
    (outside : ¬ContainsByte base (8 * rows) location) :
    (zeroWords m base rows).read location = m.read location := by
  induction rows generalizing m base with
  | zero => rfl
  | succ rows ih =>
    rw [zeroWords]
    have after : ¬ContainsByte (base + 8#64) (8 * rows) location := by
      rintro ⟨j, hj, eq⟩
      apply outside
      refine ⟨8 + j, by omega, ?_⟩
      exact eq.trans (addOffset base 8 j)
    rw [ih _ _ after]
    apply preserve_read_outside_writeN
    rintro ⟨i, hi, eq⟩
    change i < 8 at hi
    exact outside ⟨i, by omega, eq⟩

/-- The actual cleared extent has zero in every slot byte. -/
theorem zeroWords_read (m : Mem) (base : Val) (rows : Nat) (fit : 8 * rows ≤ 2 ^ 64)
    (i : Nat) (inside : i < 8 * rows) :
    (zeroWords m base rows).read (base + BitVec.ofNat 64 i) = 0 := by
  induction rows generalizing m base i with
  | zero => omega
  | succ rows ih =>
    rw [zeroWords]
    by_cases first : i < 8
    · rw [zeroWords_frame]
      · exact read_written_zero _ _ (by decide) first
      · rintro ⟨next, bounded, same⟩
        change _ = base + BitVec.ofNat 64 8 + BitVec.ofNat 64 next at same
        rw [addOffset] at same
        exact distinctOffsets base (by omega) (by omega) (by omega : i ≠ 8 + next) same
    · have address : base + BitVec.ofNat 64 i = base + 8#64 + BitVec.ofNat 64 (i - 8) := by
        change _ = base + BitVec.ofNat 64 8 + BitVec.ofNat 64 (i - 8)
        rw [addOffset, show 8 + (i - 8) = i by omega]
      rw [address]
      exact ih _ _ (by omega) _ (by omega)

/-- A newly initialized 16-bit predecessor slot reads as zero. -/
theorem zeroWords_slot (m : Mem) (base : Val) (rows : Nat) (fit : 8 * rows ≤ 2 ^ 64)
    (slot : Nat) (inside : slot < 4 * rows) :
    (zeroWords m base rows).readSize .w (base + BitVec.ofNat 64 (2 * slot)) = 0 := by
  have h : (zeroWords m base rows).readN (base + BitVec.ofNat 64 (2 * slot)) 2 =
      Mem.empty.readN (base + BitVec.ofNat 64 (2 * slot)) 2 := by
    apply Mem.readN_congr
    intro i hi
    rw [addOffset, zeroWords_read m base rows fit _ (by omega)]
    rfl
  exact h.trans (by simp [Mem.readN, Mem.read, Mem.empty])

end Snappy.CompressBlock.X86_64
