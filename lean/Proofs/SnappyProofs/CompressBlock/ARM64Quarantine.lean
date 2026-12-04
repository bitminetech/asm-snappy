import SnappyProofs.CompressBlock.ARM64Mask

namespace Snappy.CompressBlock.ARM64

open Arm64

/-- Mark selected initial contents unobservable by architectural loads until written. -/
noncomputable def quarantine (m : Memory) (hidden : Addr → Prop) : Memory := by
  classical
  exact Memory.ofFn m.read8 fun a => (m.rawPerm a).map fun p =>
    { p with lazyFree := p.lazyFree || decide (hidden a) }

theorem quarantine_perm (m : Memory) (hidden : Addr → Prop) (a : Addr) :
    (quarantine m hidden).perm a = m.perm a := by
  classical
  cases h : m.cells a with
  | none => simp [quarantine, Memory.ofFn, Memory.rawPerm, Memory.perm, h]
  | some cell =>
    rcases cell with ⟨p, b⟩
    cases p <;> simp [quarantine, Memory.ofFn, Memory.rawPerm, Memory.perm, h, Perm.rwx]

theorem quarantine_read8 (m : Memory) (hidden : Addr → Prop) (a : Addr) :
    (quarantine m hidden).read8 a = m.read8 a := rfl

theorem quarantine_read64 (m : Memory) (hidden : Addr → Prop) (a : Addr) :
    (quarantine m hidden).read64 a = m.read64 a := rfl

theorem quarantine_lazy (m : Memory) (hidden : Addr → Prop) (a : Addr)
    (unmarked : ¬hidden a) : (quarantine m hidden).isLazyFree a = m.isLazyFree a := by
  classical
  cases h : m.cells a with
  | none => simp [quarantine, Memory.ofFn, Memory.rawPerm, Memory.isLazyFree, h]
  | some cell =>
    rcases cell with ⟨p, b⟩
    cases p <;> simp [quarantine, Memory.ofFn, Memory.rawPerm, Memory.isLazyFree, h, unmarked]

theorem quarantine_marked (m : Memory) (hidden : Addr → Prop) (a : Addr)
    (mapped : (m.perm a).r = true) (marked : hidden a) :
    (quarantine m hidden).isLazyFree a = true := by
  classical
  cases h : m.cells a with
  | none => simp [Memory.perm, h] at mapped
  | some cell =>
    rcases cell with ⟨p, b⟩
    cases p with
    | none => simp [Memory.perm, h] at mapped
    | some p => simp [quarantine, Memory.ofFn, Memory.rawPerm, Memory.isLazyFree, h, marked]

theorem quarantine_marked_write (m : Memory) (hidden : Addr → Prop) (a : Addr)
    (mapped : (m.perm a).w = true) (marked : hidden a) :
    (quarantine m hidden).isLazyFree a = true := by
  classical
  cases h : m.cells a with
  | none => simp [Memory.perm, h] at mapped
  | some cell =>
    rcases cell with ⟨p, b⟩
    cases p with
    | none => simp [Memory.perm, h] at mapped
    | some p => simp [quarantine, Memory.ofFn, Memory.rawPerm, Memory.isLazyFree, h, marked]

theorem quarantine_canRead {m : Memory} {hidden : Addr → Prop} {a : Addr} {n : Nat}
    (old : m.canRead a n = true) (clear : ∀ i < n, ¬hidden (a + BitVec.ofNat 64 i)) :
    (quarantine m hidden).canRead a n = true := by
  rw [Memory.canRead, Bool.and_eq_true, allPerm_bytes, allNoLazy_bytes] at old ⊢
  exact ⟨fun i hi => by rw [quarantine_perm]; exact old.1 i hi,
    fun i hi => (quarantine_lazy m hidden _ (clear i hi)).trans (old.2 i hi)⟩

end Snappy.CompressBlock.ARM64
