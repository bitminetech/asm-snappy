import SnappyProofs.CompressBlock.ARM64Permissions

namespace Snappy.CompressBlock.ARM64

open Arm64
open SnappyProofs.ARM64Memory

theorem allPerm_bytes (m : Memory) (test : Option Perm → Bool) (base : Addr) (count : Nat) :
    m.allPerm test base count = true ↔
      ∀ i < count, test (m.perm (base + BitVec.ofNat 64 i)) = true := by
  induction count generalizing base with
  | zero => simp [Memory.allPerm]
  | succ count ih =>
    rw [Memory.allPerm, Bool.and_eq_true, ih]
    constructor
    · intro both i within
      cases i with
      | zero => simpa using both.1
      | succ i =>
        have tail := both.2 i (by omega)
        simpa only [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64] using tail
    · intro bytes
      refine ⟨by simpa using bytes 0 (by omega), ?_⟩
      intro i hi
      have tail := bytes (i + 1) (by omega)
      simpa only [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64] using tail

theorem allNoLazy_bytes (m : Memory) (base : Addr) (count : Nat) :
    m.allNoLazyFree base count = true ↔
      ∀ i < count, m.isLazyFree (base + BitVec.ofNat 64 i) = false := by
  induction count generalizing base with
  | zero => simp [Memory.allNoLazyFree]
  | succ count ih =>
    rw [Memory.allNoLazyFree, Bool.and_eq_true, ih]
    constructor
    · intro both i within
      cases i with
      | zero => simpa using both.1
      | succ i =>
        have tail := both.2 i (by omega)
        simpa only [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64] using tail
    · intro bytes
      refine ⟨by simpa using bytes 0 (by omega), ?_⟩
      intro i hi
      have tail := bytes (i + 1) (by omega)
      simpa only [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64] using tail

/-- A restricted memory may remove access permissions. Its enabled
inputs and executable bytes agree with the unrestricted memory. -/
structure MemRefines (small full : Memory) : Prop where
  read : ∀ a, (small.perm a).r = true → (full.perm a).r = true
  write : ∀ a, ((small.perm a).w && !(small.perm a).x) = true → ((full.perm a).w && !(full.perm a).x) = true
  exec : ∀ a, (small.perm a).x = true → (full.perm a).x = true
  stable : ∀ a, (small.perm a).r = true → small.isLazyFree a = false → full.isLazyFree a = false
  data : ∀ a, ((small.perm a).r = true ∧ small.isLazyFree a = false) ∨ (small.perm a).x = true → small.read8 a = full.read8 a
  written : ∀ a, ((small.perm a).w && !(small.perm a).x) = true → small.isLazyFree a = false →
    small.read8 a = full.read8 a

theorem MemRefines.canRead {small full : Memory} (sub : MemRefines small full) {base : Addr} {n : Nat}
    (available : small.canRead base n = true) : full.canRead base n = true := by
  rw [Memory.canRead, Bool.and_eq_true, allPerm_bytes, allNoLazy_bytes] at available ⊢
  exact ⟨fun i hi => sub.read _ (available.1 i hi), fun i hi => sub.stable _ (available.1 i hi) (available.2 i hi)⟩

theorem MemRefines.canWrite {small full : Memory} (sub : MemRefines small full) {base : Addr} {n : Nat}
    (available : small.canWrite base n = true) : full.canWrite base n = true := by
  rw [Memory.canWrite, allPerm_bytes] at available ⊢
  exact fun i hi => sub.write _ (available i hi)

theorem MemRefines.canExec {small full : Memory} (sub : MemRefines small full) {base : Addr} {n : Nat}
    (available : small.canExec base n = true) : full.canExec base n = true := by
  rw [Memory.canExec, allPerm_bytes] at available ⊢
  exact fun i hi => sub.exec _ (available i hi)

private theorem MemRefines.readOffsets {small full : Memory} (sub : MemRefines small full) {base : Addr} {n : Nat}
    (available : small.canRead base n = true) :
    ∀ i < n, small.read8 (base + BitVec.ofNat 64 i) = full.read8 (base + BitVec.ofNat 64 i) := by
  rw [Memory.canRead, Bool.and_eq_true, allPerm_bytes, allNoLazy_bytes] at available
  exact fun i hi => sub.data _ (Or.inl ⟨available.1 i hi, available.2 i hi⟩)

theorem MemRefines.readSized {small full : Memory} (sub : MemRefines small full) {a : Addr} {width : MemWidth} {signed : Bool}
    (available : small.canRead a width.bytes = true) : small.readSized width signed a = full.readSized width signed a := by
  have bytes := sub.readOffsets available
  cases width
  · have one := bytes 0 (by decide)
    simp only [BitVec.add_zero] at one
    simp only [Memory.readSized, one]
  · simp only [Memory.readSized, Memory.read16, bytes 0 (by decide), bytes 1 (by decide)]
  · simp only [Memory.readSized, Memory.read32, bytes 0 (by decide), bytes 1 (by decide),
      bytes 2 (by decide), bytes 3 (by decide)]
  · simp only [Memory.readSized, Memory.read64, bytes 0 (by decide), bytes 1 (by decide),
      bytes 2 (by decide), bytes 3 (by decide), bytes 4 (by decide), bytes 5 (by decide),
      bytes 6 (by decide), bytes 7 (by decide)]

theorem MemRefines.readOpcode {small full : Memory} (sub : MemRefines small full) {a : Addr}
    (available : small.canExec a 4 = true) : small.read32 a = full.read32 a := by
  rw [Memory.canExec, allPerm_bytes] at available
  have bytes (i : Nat) (hi : i < 4) :
      small.read8 (a + BitVec.ofNat 64 i) = full.read8 (a + BitVec.ofNat 64 i) :=
    sub.data _ (Or.inr (available i hi))
  simp only [Memory.read32, bytes 0 (by decide), bytes 1 (by decide),
    bytes 2 (by decide), bytes 3 (by decide)]

theorem MemRefines.image {base : Addr} {small full : Memory}
    (sub : MemRefines small full) (loaded : HasImage base small) : HasImage base full := by
  intro i
  obtain ⟨align, available, equal⟩ := loaded i
  exact ⟨align, sub.canExec available, (sub.readOpcode available).symm.trans equal⟩

theorem MemRefines.write8 {small full : Memory} (sub : MemRefines small full) (a : Addr) (byte : BitVec 8) :
    MemRefines (small.write8 a byte) (full.write8 a byte) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro addr
    simp only [write8_perm]
    exact sub.read addr
  · intro addr
    simp only [write8_perm]
    exact sub.write addr
  · intro addr
    simp only [write8_perm]
    exact sub.exec addr
  · intro addr readable stable
    rw [write8_perm] at readable
    by_cases equal : addr = a
    · subst addr
      cases h : full.rawPerm a <;> simp [Memory.write8, Memory.isLazyFree, h]
    · have old : small.isLazyFree addr = false := by
        simpa [Memory.write8, Memory.isLazyFree, equal] using stable
      simpa [Memory.write8, Memory.isLazyFree, equal] using sub.stable addr readable old
  · intro addr visible
    simp only [write8_perm] at visible
    by_cases equal : addr = a
    · subst addr
      simp [Memory.write8, Memory.read8]
    · have old : ((small.perm addr).r = true ∧ small.isLazyFree addr = false) ∨
          (small.perm addr).x = true := by
        simpa [Memory.write8, Memory.isLazyFree, equal] using visible
      simpa [Memory.write8, Memory.read8, equal] using sub.data addr old
  · intro addr write visible
    simp only [write8_perm] at write
    by_cases equal : addr = a
    · subst addr
      simp [Memory.write8, Memory.read8]
    · have old : small.isLazyFree addr = false := by
        simpa [Memory.write8, Memory.isLazyFree, equal] using visible
      simpa [Memory.write8, Memory.read8, equal] using sub.written addr write old

theorem MemRefines.writeSized {small full : Memory} (sub : MemRefines small full)
    (a value : Addr) (width : MemWidth) :
    MemRefines (small.writeSized width a value) (full.writeSized width a value) := by
  cases width
  · exact sub.write8 _ _
  · unfold Memory.writeSized Memory.write16
    iterate 2 apply MemRefines.write8
    exact sub
  · unfold Memory.writeSized Memory.write32
    iterate 4 apply MemRefines.write8
    exact sub
  · unfold Memory.writeSized Memory.write64
    iterate 8 apply MemRefines.write8
    exact sub

end Snappy.CompressBlock.ARM64
