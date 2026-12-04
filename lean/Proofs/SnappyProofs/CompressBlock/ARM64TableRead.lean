import SnappyProofs.CompressBlock.ZeroTable
import SnappyProofs.CompressBlock.ARM64MemoryRefinement

namespace Snappy.CompressBlock.ARM64

open Arm64
open SnappyProofs.ARM64Memory

private theorem store_nolazy (m : Memory) (writeAt addr : Addr) (value : BitVec 8)
    (h : addr = writeAt ∨ m.isLazyFree addr = false) :
    (m.write8 writeAt value).isLazyFree addr = false := by
  by_cases eq : addr = writeAt
  · subst addr
    cases hp : m.rawPerm writeAt <;> simp [Memory.write8, Memory.isLazyFree, hp]
  · simpa [Memory.write8, Memory.isLazyFree, eq] using h.resolve_left eq

private theorem word_nolazy (m : Memory) (writeAt addr : Addr) (value : Addr)
    (h : (∃ i < 8, addr = writeAt + BitVec.ofNat 64 i) ∨ m.isLazyFree addr = false) :
    (m.write64 writeAt value).isLazyFree addr = false := by
  unfold Memory.write64
  rcases h with ⟨i, within, eq⟩ | available
  · have options : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (repeat first | exact store_nolazy _ _ _ _ (.inl eq) | apply store_nolazy; right)
  · iterate 8 apply store_nolazy; right
    exact available

private theorem zeros_perm (m : Memory) (base : Addr) (rows : Nat) (a : Addr) :
    (zeroTableMemory m base rows).perm a = m.perm a := by
  induction rows generalizing m base with
  | zero => rfl
  | succ rows ih =>
    simp only [zeroTableMemory, ih, zeroPairMemory, write64_perm]

private theorem zeros_nolazy (m : Memory) (base addr : Addr) (rows : Nat)
    (h : (∃ i < 16 * rows, addr = base + BitVec.ofNat 64 i) ∨ m.isLazyFree addr = false) :
    (zeroTableMemory m base rows).isLazyFree addr = false := by
  induction rows generalizing m base with
  | zero =>
    rcases h with ⟨i, hi, _⟩ | available
    · omega
    · exact available
  | succ rows ih =>
    rw [zeroTableMemory]
    apply ih
    unfold zeroPairMemory
    rcases h with ⟨i, hi, eq⟩ | available
    · by_cases first : i < 8
      · exact .inr (word_nolazy _ _ _ _ (.inr (word_nolazy _ _ _ _ (.inl ⟨i, first, eq⟩))))
      · by_cases second : i < 16
        · right
          apply word_nolazy
          left
          refine ⟨i - 8, by omega, ?_⟩
          change addr = base + BitVec.ofNat 64 8 + BitVec.ofNat 64 (i - 8)
          rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 8 + (i - 8) = i by omega]
          exact eq
        · left
          refine ⟨i - 16, by omega, ?_⟩
          change addr = base + BitVec.ofNat 64 16 + BitVec.ofNat 64 (i - 16)
          rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 16 + (i - 16) = i by omega]
          exact eq
    · exact .inr (word_nolazy _ _ _ _ (.inr (word_nolazy _ _ _ _ (.inr available))))

theorem zeroes_keep_read {m : Memory} {base addr : Addr} {rows n : Nat}
    (h : m.canRead addr n = true) :
    (zeroTableMemory m base rows).canRead addr n = true := by
  rw [Memory.canRead, Bool.and_eq_true, allPerm_bytes, allNoLazy_bytes] at h ⊢
  exact ⟨fun i hi => by rw [zeros_perm]; exact h.1 i hi,
    fun i hi => zeros_nolazy _ _ _ _ (.inr (h.2 i hi))⟩

theorem zeroes_enable_read {m : Memory} {base : Addr} {rows offset n : Nat}
    (fit : offset + n ≤ 16 * rows)
    (h : m.allPerm (·.r) (base + BitVec.ofNat 64 offset) n = true) :
    (zeroTableMemory m base rows).canRead (base + BitVec.ofNat 64 offset) n = true := by
  rw [allPerm_bytes] at h
  rw [Memory.canRead, Bool.and_eq_true, allPerm_bytes, allNoLazy_bytes]
  refine ⟨fun i hi => by rw [zeros_perm]; exact h i hi, ?_⟩
  intro i hi
  apply zeros_nolazy
  left
  exact ⟨offset + i, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]⟩

theorem zeroes_keep_write {m : Memory} {base addr : Addr} {rows n : Nat}
    (h : m.canWrite addr n = true) :
    (zeroTableMemory m base rows).canWrite addr n = true := by
  rw [Memory.canWrite, allPerm_bytes] at h ⊢
  intro i hi
  rw [zeros_perm]
  exact h i hi

end Snappy.CompressBlock.ARM64
