import SnappyProofs.FrameCompress.ARM64Path

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory

theorem allPerm_slice {m : Memory} {test : Option Perm → Bool} {base : Addr}
    {size : Nat} (granted : m.allPerm test base size = true) (offset width : Nat)
    (inside : offset + width ≤ size) :
    m.allPerm test (base + BitVec.ofNat 64 offset) width = true := by
  induction size generalizing base offset width with
  | zero =>
    obtain rfl : width = 0 := by omega
    rfl
  | succ size ih =>
    have both : test (m.perm base) = true ∧ m.allPerm test (base + 1#64) size = true := by
      simpa only [Memory.allPerm, Bool.and_eq_true] using granted
    cases offset with
    | zero =>
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      cases width with
      | zero => rfl
      | succ width =>
        simp only [Memory.allPerm, Bool.and_eq_true, both.1, true_and]
        simpa using ih both.2 0 width (by omega)
    | succ offset =>
      have suffix := ih both.2 offset width (by omega)
      simpa only [BitVec.ofNat_add, Nat.succ_eq_add_one, BitVec.add_assoc, BitVec.add_comm (1#64)] using suffix

theorem canWrite_slice {m : Memory} {base : Addr} {size : Nat}
    (granted : m.canWrite base size = true) (offset width : Nat) (inside : offset + width ≤ size) :
    m.canWrite (base + BitVec.ofNat 64 offset) width = true :=
  allPerm_slice granted offset width inside

theorem sized_permissions (memory : Memory) (width : MemWidth) (dest value address : Addr) :
    (memory.writeSized width dest value).perm address = memory.perm address := by
  cases width <;> simp only [Memory.writeSized, Memory.write16, Memory.write32, write8_perm, write64_perm]

private theorem outside8 (memory : Memory) (dest address : Addr) (value : BitVec 8) (apart : address ≠ dest) :
    (memory.write8 dest value).cells address = memory.cells address := by
  simp [Memory.write8, apart]

theorem sized_outside (memory : Memory) (width : MemWidth) (dest value address : Addr)
    (apart : ∀ i < width.bytes, address ≠ dest + BitVec.ofNat 64 i) :
    (memory.writeSized width dest value).cells address = memory.cells address := by
  cases width
  · have at0 : address ≠ dest := by simpa using apart 0 (by decide)
    exact outside8 _ _ _ _ at0
  · simp only [Memory.writeSized, Memory.write16]
    rw [outside8 _ _ _ _ (apart 1 (by decide)), outside8 _ _ _ _ (apart 0 (by decide))]
  · simp only [Memory.writeSized, Memory.write32]
    rw [outside8 _ _ _ _ (apart 3 (by decide)), outside8 _ _ _ _ (apart 2 (by decide)),
      outside8 _ _ _ _ (apart 1 (by decide)), outside8 _ _ _ _ (apart 0 (by decide))]
  · exact write64_cells_outside _ _ _ _ apart

theorem Loaded.writeSized {base : Addr} {memory : Memory} (loaded : Loaded base memory)
    (width : MemWidth) (dest value : Addr)
    (apart : ∀ (site : Fin Image.arm64Words.length) lane, lane < 4 →
      ∀ i < width.bytes, base + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 lane ≠
      dest + BitVec.ofNat 64 i) :
    Loaded base (memory.writeSized width dest value) :=
  loaded.cells (fun loc => sized_permissions memory width dest value loc)
    (fun site lane within => sized_outside memory width dest value _ (apart site lane within))

theorem readable_of_window {m n : Memory} {base : Addr} {width : Nat}
    (permissions : ∀ a, m.perm a = n.perm a)
    (same : ∀ i < width, m.cells (base + BitVec.ofNat 64 i) = n.cells (base + BitVec.ofNat 64 i))
    (readable : n.canRead base width = true) : m.canRead base width = true := by
  have lazy : m.allNoLazyFree base width = n.allNoLazyFree base width := by
    clear readable
    induction width generalizing base with
    | zero => rfl
    | succ width ih =>
      have first : m.cells base = n.cells base := by simpa using same 0 (by omega)
      have rest : ∀ i < width, m.cells (base + 1#64 + BitVec.ofNat 64 i) =
          n.cells (base + 1#64 + BitVec.ofNat 64 i) := by
        intro i within
        simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using same (1 + i) (by omega)
      simp only [Memory.allNoLazyFree, Memory.isLazyFree, first, ih rest]
  unfold Memory.canRead at *
  rwa [allPerm_eq permissions, lazy]

end Snappy.FrameCompress.ARM64
