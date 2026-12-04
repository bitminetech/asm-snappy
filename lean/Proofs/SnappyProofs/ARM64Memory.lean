import Arm64.Trusted.ISA.Semantics

namespace SnappyProofs.ARM64Memory

open Arm64

theorem write8_perm (m : Memory) (dest addr : BitVec 64) (value : BitVec 8) :
    (m.write8 dest value).perm addr = m.perm addr := by
  by_cases same : addr = dest
  · subst dest
    cases cell : m.cells addr with
    | none => simp [Memory.write8, Memory.perm, Memory.rawPerm, cell]
    | some contents =>
      obtain ⟨p, b⟩ := contents
      cases p with
      | none => simp [Memory.write8, Memory.perm, Memory.rawPerm, cell]
      | some p => simp [Memory.write8, Memory.perm, Memory.rawPerm, Perm.rwx, cell]
  · simp [Memory.write8, Memory.perm, same]

theorem write64_perm (m : Memory) (dest addr value : BitVec 64) :
    (m.write64 dest value).perm addr = m.perm addr := by
  simp only [Memory.write64, write8_perm]

theorem allPerm_eq {m n : Memory} (permissions : ∀ a, m.perm a = n.perm a)
    (pred : Option Perm → Bool) (base : BitVec 64) (count : Nat) :
    m.allPerm pred base count = n.allPerm pred base count := by
  induction count generalizing base with
  | zero => rfl
  | succ count ih => simp only [Memory.allPerm, permissions, ih]

theorem write64_canWrite (m : Memory) (dest value base : BitVec 64) (count : Nat) :
    (m.write64 dest value).canWrite base count = m.canWrite base count := by
  exact allPerm_eq (fun a => write64_perm m dest a value) _ _ _

private theorem write8_keeps_readable (m : Memory) (dest base : BitVec 64) (value : BitVec 8)
    (count : Nat) (readable : m.canRead base count = true) :
    (m.write8 dest value).canRead base count = true := by
  unfold Memory.canRead at readable ⊢
  rw [Bool.and_eq_true] at readable ⊢
  obtain ⟨perm, lazy⟩ := readable
  refine ⟨(allPerm_eq (fun a => write8_perm m dest a value) _ _ _).trans perm, ?_⟩
  clear perm
  induction count generalizing base with
  | zero => rfl
  | succ count ih =>
    simp only [Memory.allNoLazyFree, Bool.and_eq_true] at lazy ⊢
    refine ⟨?_, ih _ lazy.2⟩
    by_cases same : base = dest
    · subst base
      cases h : m.rawPerm dest <;> simp [Memory.isLazyFree, Memory.write8, h]
    · simpa [Memory.isLazyFree, Memory.write8, same] using lazy.1

theorem write8_preserves_readability (m : Memory) (dest base : BitVec 64) (value : BitVec 8)
    (count : Nat) (readable : m.canRead base count = true) :
    (m.write8 dest value).canRead base count = true :=
  write8_keeps_readable m dest base value count readable

theorem write64_keeps_readable (m : Memory) (dest value base : BitVec 64) (count : Nat)
    (readable : m.canRead base count = true) : (m.write64 dest value).canRead base count = true := by
  unfold Memory.write64
  iterate 8 apply write8_keeps_readable
  exact readable

theorem write64_canExec (m : Memory) (dest value base : BitVec 64) (count : Nat) :
    (m.write64 dest value).canExec base count = m.canExec base count := by
  exact allPerm_eq (fun a => write64_perm m dest a value) _ _ _

theorem write64_cells_outside (memory : Memory) (dest addr value : BitVec 64)
    (outside : ∀ i < 8, addr ≠ dest + BitVec.ofNat 64 i) :
    (memory.write64 dest value).cells addr = memory.cells addr := by
  have h0 : addr ≠ dest := by simpa using outside 0 (by decide)
  have h1 : addr ≠ dest + 1#64 := outside 1 (by decide)
  have h2 : addr ≠ dest + 2#64 := outside 2 (by decide)
  have h3 : addr ≠ dest + 3#64 := outside 3 (by decide)
  have h4 : addr ≠ dest + 4#64 := outside 4 (by decide)
  have h5 : addr ≠ dest + 5#64 := outside 5 (by decide)
  have h6 : addr ≠ dest + 6#64 := outside 6 (by decide)
  have h7 : addr ≠ dest + 7#64 := outside 7 (by decide)
  simp [Memory.write64, Memory.write8, h0, h1, h2, h3, h4, h5, h6, h7]

theorem write64_read16_outside (m : Memory) (dest addr value : BitVec 64)
    (outside : ∀ i < 2, ∀ j < 8, addr + BitVec.ofNat 64 i ≠ dest + BitVec.ofNat 64 j) :
    (m.write64 dest value).read16 addr = m.read16 addr := by
  have h (i : Nat) (small : i < 2) :
      (m.write64 dest value).cells (addr + BitVec.ofNat 64 i) =
        m.cells (addr + BitVec.ofNat 64 i) :=
    write64_cells_outside m dest _ value (outside i small)
  simp only [Memory.read16, Memory.read8, h 0 (by decide), h 1 (by decide)]

theorem write64_read32_outside (m : Memory) (dest addr value : BitVec 64)
    (outside : ∀ i < 4, ∀ j < 8, addr + BitVec.ofNat 64 i ≠ dest + BitVec.ofNat 64 j) :
    (m.write64 dest value).read32 addr = m.read32 addr := by
  have h (i : Nat) (small : i < 4) :
      (m.write64 dest value).cells (addr + BitVec.ofNat 64 i) =
        m.cells (addr + BitVec.ofNat 64 i) :=
    write64_cells_outside m dest _ value (outside i small)
  simp only [Memory.read32, Memory.read8, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem write64_read64_outside (m : Memory) (dest addr value : BitVec 64)
    (outside : ∀ i < 8, ∀ j < 8, addr + BitVec.ofNat 64 i ≠ dest + BitVec.ofNat 64 j) :
    (m.write64 dest value).read64 addr = m.read64 addr := by
  have h (i : Nat) (small : i < 8) :
      (m.write64 dest value).cells (addr + BitVec.ofNat 64 i) =
        m.cells (addr + BitVec.ofNat 64 i) :=
    write64_cells_outside m dest _ value (outside i small)
  simp only [Memory.read64, Memory.read8, h 0 (by decide), h 1 (by decide), h 2 (by decide),
    h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

private theorem read8_write8 (m : Memory) (dest addr : BitVec 64) (value : BitVec 8) :
    (m.write8 dest value).read8 addr = if addr = dest then value else m.read8 addr := by
  by_cases same : addr = dest <;> simp [Memory.read8, Memory.write8, same]

/-- A word reload recovers its eight little-endian bytes after a store. -/
theorem write64_read64_same (m : Memory) (addr value : BitVec 64) :
    (m.write64 addr value).read64 addr = value := by
  have starts (offset : BitVec 64) : (addr = addr + offset) ↔ 0#64 = offset := by
    constructor
    · intro h
      exact (BitVec.add_right_inj addr).mp ((BitVec.add_zero addr).trans h)
    · intro h
      rw [← h, BitVec.add_zero]
  simp [Memory.read64, Memory.write64, read8_write8, BitVec.add_right_inj, starts]
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  exact BitVec.extractLsb'_eq_self

theorem write64_read64_slot (m : Memory) (base value : BitVec 64) (i j : Nat)
    (hi : i < 128) (hj : j < 128) (alI : i % 8 = 0) (alJ : j % 8 = 0) :
    (m.write64 (base + BitVec.ofNat 64 j) value).read64 (base + BitVec.ofNat 64 i) =
      if i = j then value else m.read64 (base + BitVec.ofNat 64 i) := by
  by_cases same : i = j
  · subst j
    simp only [ite_true, write64_read64_same]
  · rw [ite_eq_right same]
    apply write64_read64_outside
    intro k hk l hl equal
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at equal
    have numbers := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp equal)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i + k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j + l < 2 ^ 64)] at numbers
    omega

theorem read64_eq_of_cells (m n : Memory) (addr : BitVec 64)
    (same : ∀ i < 8, m.cells (addr + BitVec.ofNat 64 i) = n.cells (addr + BitVec.ofNat 64 i)) :
    m.read64 addr = n.read64 addr := by
  simp only [Memory.read64, Memory.read8, same 0 (by decide), same 1 (by decide),
    same 2 (by decide), same 3 (by decide), same 4 (by decide), same 5 (by decide),
    same 6 (by decide), same 7 (by decide)]

theorem read32_eq_of_cells (m n : Memory) (addr : BitVec 64)
    (same : ∀ i < 4, m.cells (addr + BitVec.ofNat 64 i) = n.cells (addr + BitVec.ofNat 64 i)) :
    m.read32 addr = n.read32 addr := by
  simp only [Memory.read32, Memory.read8, same 0 (by decide), same 1 (by decide),
    same 2 (by decide), same 3 (by decide)]

end SnappyProofs.ARM64Memory
