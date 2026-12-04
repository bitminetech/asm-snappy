import SnappyProofs.CompressBlock.ARM64MemoryRefinement

namespace Snappy.CompressBlock.ARM64

open Arm64

/-- Every permission granted by a memory map belongs to the corresponding extent. -/
structure PermissionsWithin (m : Memory) (reads writes executes : Addr → Prop) : Prop where
  read : ∀ a, (m.perm a).r = true → reads a
  write : ∀ a, ((m.perm a).w && !(m.perm a).x) = true → writes a
  exec : ∀ a, (m.perm a).x = true → executes a

theorem PermissionsWithin.ofPerm {m n : Memory} {r w x : Addr → Prop}
    (h : PermissionsWithin m r w x) (permissions : ∀ a, n.perm a = m.perm a) :
    PermissionsWithin n r w x where
  read a := by rw [permissions]; exact h.read a
  write a := by rw [permissions]; exact h.write a
  exec a := by rw [permissions]; exact h.exec a

/-- Retain each old permission only at addresses in the corresponding extent. -/
noncomputable def maskMemory (m : Memory) (reads writes executes : Addr → Prop) : Memory := by
  classical
  exact Memory.ofFn m.read8 fun a => (m.rawPerm a).map fun p =>
    { p with
      r := p.r && decide (reads a)
      w := (p.w && !p.x) && decide (writes a)
      x := p.x && decide (executes a) }

private theorem mask_flags (m : Memory) (reads writes executes : Addr → Prop) (a : Addr) :
    ((maskMemory m reads writes executes).perm a).r = true ↔ (m.perm a).r = true ∧ reads a := by
  classical
  cases cells : m.cells a with
  | none => simp [maskMemory, Memory.ofFn, Memory.rawPerm, Memory.perm, cells]
  | some cell =>
    rcases cell with ⟨p, byte⟩
    cases p <;> simp [maskMemory, Memory.ofFn, Memory.rawPerm, Memory.perm, Perm.rwx, cells]

private theorem mask_write (m : Memory) (reads writes executes : Addr → Prop) (a : Addr) :
    (((maskMemory m reads writes executes).perm a).w &&
      !((maskMemory m reads writes executes).perm a).x) = true ↔
      ((m.perm a).w && !(m.perm a).x) = true ∧ writes a := by
  classical
  cases cells : m.cells a with
  | none => simp [maskMemory, Memory.ofFn, Memory.rawPerm, Memory.perm, cells]
  | some cell =>
    rcases cell with ⟨p, byte⟩
    cases p with
    | none => simp [maskMemory, Memory.ofFn, Memory.rawPerm, Memory.perm, cells]
    | some p => cases hx : p.x <;>
      simp [maskMemory, Memory.ofFn, Memory.rawPerm, Memory.perm, Perm.rwx, cells, hx]

private theorem mask_exec (m : Memory) (reads writes executes : Addr → Prop) (a : Addr) :
    ((maskMemory m reads writes executes).perm a).x = true ↔ (m.perm a).x = true ∧ executes a := by
  classical
  cases cells : m.cells a with
  | none => simp [maskMemory, Memory.ofFn, Memory.rawPerm, Memory.perm, cells]
  | some cell =>
    rcases cell with ⟨p, byte⟩
    cases p <;> simp [maskMemory, Memory.ofFn, Memory.rawPerm, Memory.perm, Perm.rwx, cells]

private theorem mask_lazy (m : Memory) (r w x : Addr → Prop) (a : Addr) :
    (maskMemory m r w x).isLazyFree a = m.isLazyFree a := by
  classical
  cases cells : m.cells a with
  | none => simp [maskMemory, Memory.ofFn, Memory.rawPerm, Memory.isLazyFree, cells]
  | some cell =>
    rcases cell with ⟨p, byte⟩
    cases p <;> simp [maskMemory, Memory.ofFn, Memory.rawPerm, Memory.isLazyFree, cells]

theorem mask_read8 (m : Memory) (r w x : Addr → Prop) (a : Addr) :
    (maskMemory m r w x).read8 a = m.read8 a := rfl

theorem mask_read64 (m : Memory) (r w x : Addr → Prop) (a : Addr) :
    (maskMemory m r w x).read64 a = m.read64 a := rfl

theorem mask_read32 (m : Memory) (r w x : Addr → Prop) (a : Addr) :
    (maskMemory m r w x).read32 a = m.read32 a := rfl

theorem mask_refines (m : Memory) (r w x : Addr → Prop) : MemRefines (maskMemory m r w x) m where
  read a h := ((mask_flags m r w x a).mp h).1
  write a h := ((mask_write m r w x a).mp h).1
  exec a h := ((mask_exec m r w x a).mp h).1
  stable a _ := by rw [mask_lazy]; exact id
  data a _ := mask_read8 m r w x a
  written a _ _ := mask_read8 m r w x a

theorem mask_permissions (m : Memory) (r w x : Addr → Prop) : PermissionsWithin (maskMemory m r w x) r w x where
  read a h := ((mask_flags m r w x a).mp h).2
  write a h := ((mask_write m r w x a).mp h).2
  exec a h := ((mask_exec m r w x a).mp h).2

theorem mask_canRead {m : Memory} {r w x : Addr → Prop} {a : Addr} {n : Nat}
    (old : m.canRead a n = true) (allow : ∀ i < n, r (a + BitVec.ofNat 64 i)) :
    (maskMemory m r w x).canRead a n = true := by
  rw [Memory.canRead, Bool.and_eq_true, allPerm_bytes, allNoLazy_bytes] at old ⊢
  exact ⟨fun i hi => (mask_flags m r w x _).mpr ⟨old.1 i hi, allow i hi⟩,
    fun i hi => (mask_lazy m r w x _).trans (old.2 i hi)⟩

theorem mask_readPerm {m : Memory} {r w x : Addr → Prop} {a : Addr} {n : Nat}
    (old : m.allPerm (·.r) a n = true) (allow : ∀ i < n, r (a + BitVec.ofNat 64 i)) :
    (maskMemory m r w x).allPerm (·.r) a n = true := by
  rw [allPerm_bytes] at old ⊢
  exact fun i hi => (mask_flags m r w x _).mpr ⟨old i hi, allow i hi⟩

theorem mask_canWrite {m : Memory} {r w x : Addr → Prop} {a : Addr} {n : Nat}
    (old : m.canWrite a n = true) (allow : ∀ i < n, w (a + BitVec.ofNat 64 i)) :
    (maskMemory m r w x).canWrite a n = true := by
  rw [Memory.canWrite, allPerm_bytes] at old ⊢
  exact fun i hi => (mask_write m r w x _).mpr ⟨old i hi, allow i hi⟩

theorem mask_canExec {m : Memory} {r w x : Addr → Prop} {a : Addr} {n : Nat}
    (old : m.canExec a n = true) (allow : ∀ i < n, x (a + BitVec.ofNat 64 i)) :
    (maskMemory m r w x).canExec a n = true := by
  rw [Memory.canExec, allPerm_bytes] at old ⊢
  exact fun i hi => (mask_exec m r w x _).mpr ⟨old i hi, allow i hi⟩

end Snappy.CompressBlock.ARM64
