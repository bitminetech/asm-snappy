import SnappyProofs.CompressBlock.ARM64TableInit
import SnappyProofs.CompressBlock.ARM64LiteralBytes
import SnappyProofs.CompressBlock.CandidateTable
import SnappyProofs.ARM64Memory

namespace Snappy.CompressBlock.ARM64
open Arm64
open SnappyProofs.ARM64Memory

private theorem addr_sum (base : Addr) (i j : Nat) :
    base + BitVec.ofNat 64 i + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

private theorem apart (base : Addr) {i j : Nat} (iFits : i < 2 ^ 64)
    (jFits : j < 2 ^ 64) (different : i ≠ j) :
    base + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
  intro h
  have values := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp h)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt iFits, Nat.mod_eq_of_lt jFits] at values
  exact different values

private theorem zero_slot_word (m : Memory) (base : Addr) (i : Nat) (bound : i < 4) :
    (m.write64 base 0).read16 (slotAddress base i) = 0 := by
  have byte (j : Nat) (fits : j < 8) :
      (m.write64 base 0).read8 (base + BitVec.ofNat 64 j) = 0#8 := by
    rw [← read64_extract _ base j fits, write64_read64_same]
    exact BitVec.extractLsb'_zero
  unfold slotAddress Memory.read16
  rw [addr_sum, addr_sum, Nat.add_zero, byte _ (by omega), byte _ (by omega)]
  rfl

private theorem zero_pair_cells_outside (m : Memory) (base a : Addr)
    (outside : ∀ i < 16, a ≠ base + BitVec.ofNat 64 i) :
    (zeroPairMemory m base).cells a = m.cells a := by
  unfold zeroPairMemory
  have first : ∀ i < 8, a ≠ base + BitVec.ofNat 64 i := fun i hi => outside i (by omega)
  have second : ∀ i < 8, a ≠ base + 8 + BitVec.ofNat 64 i := by
    intro i hi
    change a ≠ base + BitVec.ofNat 64 8 + BitVec.ofNat 64 i
    rw [addr_sum]
    exact outside (8 + i) (by omega)
  rw [write64_cells_outside _ _ _ _ second, write64_cells_outside _ _ _ _ first]

private theorem zero_pair_slots (m : Memory) (base : Addr) (i : Nat) (bound : i < 8) :
    (zeroPairMemory m base).read16 (slotAddress base i) = 0 := by
  by_cases first : i < 4
  · unfold zeroPairMemory
    have outside : ∀ a < 2, ∀ b < 8,
        slotAddress base i + BitVec.ofNat 64 a ≠ base + 8 + BitVec.ofNat 64 b := by
      intro a ha b hb
      change base + BitVec.ofNat 64 (2 * i) + BitVec.ofNat 64 a ≠
        base + BitVec.ofNat 64 8 + BitVec.ofNat 64 b
      rw [addr_sum, addr_sum]
      exact apart base (by omega) (by omega) (by omega)
    rw [write64_read16_outside _ _ _ _ outside]
    exact zero_slot_word m base i first
  · let j := i - 4
    have shift : slotAddress base i = slotAddress (base + 8) j := by
      change base + BitVec.ofNat 64 (2 * i) = base + BitVec.ofNat 64 8 + BitVec.ofNat 64 (2 * j)
      rw [addr_sum, show 8 + 2 * j = 2 * i by dsimp only [j]; omega]
    rw [shift]
    exact zero_slot_word (m.write64 base 0) (base + 8) j (by dsimp only [j]; omega)

theorem zero_table_cells_outside (m : Memory) (base a : Addr) (n : Nat)
    (outside : ∀ i < 16 * n, a ≠ base + BitVec.ofNat 64 i) :
    (zeroTableMemory m base n).cells a = m.cells a := by
  induction n generalizing m base with
  | zero => rfl
  | succ n ih =>
    have outsideRest : ∀ i < 16 * n, a ≠ base + 16 + BitVec.ofNat 64 i := by
      intro i hi
      change a ≠ base + BitVec.ofNat 64 16 + BitVec.ofNat 64 i
      rw [addr_sum]
      exact outside (16 + i) (by omega)
    rw [zeroTableMemory, ih _ _ outsideRest]
    exact zero_pair_cells_outside m base a (fun i hi => outside i (by omega))

/-- All actual halfword slots covered by the linked table clear contain
zero, supporting the first predecessor invariant. -/
theorem zero_table_slots (m : Memory) (base : Addr) (n : Nat) (fits : 16 * n ≤ 2 ^ 64) :
    ∀ i < 8 * n, (zeroTableMemory m base n).read16 (slotAddress base i) = 0 := by
  induction n generalizing base m with
  | zero => omega
  | succ n ih =>
    intro i bound
    by_cases first : i < 8
    · rw [zeroTableMemory]
      have cells : ∀ k < 2, (zeroTableMemory (zeroPairMemory m base) (base + 16) n).cells
          (slotAddress base i + BitVec.ofNat 64 k) =
          (zeroPairMemory m base).cells (slotAddress base i + BitVec.ofNat 64 k) := by
        intro k hk
        apply zero_table_cells_outside
        intro j hj
        change base + BitVec.ofNat 64 (2 * i) + BitVec.ofNat 64 k ≠
          base + BitVec.ofNat 64 16 + BitVec.ofNat 64 j
        rw [addr_sum, addr_sum]
        exact apart base (by omega) (by omega) (by omega)
      have halfword : (zeroTableMemory (zeroPairMemory m base) (base + 16) n).read16 (slotAddress base i) =
          (zeroPairMemory m base).read16 (slotAddress base i) := by
        simp only [Memory.read16, Memory.read8, cells 0 (by decide), cells 1 (by decide)]
      rw [halfword]
      exact zero_pair_slots m base i first
    · let j := i - 8
      have shift : slotAddress base i = slotAddress (base + 16) j := by
        change base + BitVec.ofNat 64 (2 * i) = base + BitVec.ofNat 64 16 + BitVec.ofNat 64 (2 * j)
        rw [addr_sum, show 16 + 2 * j = 2 * i by dsimp only [j]; omega]
      rw [zeroTableMemory, shift]
      exact ih (zeroPairMemory m base) (base + 16) (by omega) j (by dsimp only [j]; omega)

end Snappy.CompressBlock.ARM64
