import SnappyProofs.CompressBlock.WriteSpan
import SnappyProofs.CompressBlock.ARM64ProbeLayout

namespace Snappy.CompressBlock.ARM64

open Arm64

/-- Raw bytes and their mapping permissions agree on a complete interval. -/
def CellsAgree (a b : Memory) (start : Addr) (width : Nat) : Prop :=
  ∀ i < width, a.cells (start + BitVec.ofNat 64 i) = b.cells (start + BitVec.ofNat 64 i)

private theorem CellsAgree.first {m n : Memory} {start : Addr} {width : Nat}
    (same : CellsAgree m n start (width + 1)) : m.cells start = n.cells start := by
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using same 0 (by omega)

private theorem CellsAgree.rest {m n : Memory} {start : Addr} {width : Nat}
    (same : CellsAgree m n start (width + 1)) : CellsAgree m n (start + 1) width := by
  intro i inRange
  change m.cells (start + BitVec.ofNat 64 1 + BitVec.ofNat 64 i) =
    n.cells (start + BitVec.ofNat 64 1 + BitVec.ofNat 64 i)
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact same (1 + i) (by omega)

private theorem CellsAgree.allPerm {m n : Memory} {start : Addr} {width : Nat}
    (same : CellsAgree m n start width) (select : Option Perm → Bool) :
    m.allPerm select start width = n.allPerm select start width := by
  induction width generalizing start with
  | zero => rfl
  | succ width ih =>
    have tail := ih (start := start + 1#64) same.rest
    simp only [Memory.allPerm, tail, Memory.perm, same.first]

private theorem CellsAgree.noLazy {m n : Memory} {start : Addr} {width : Nat}
    (same : CellsAgree m n start width) :
    m.allNoLazyFree start width = n.allNoLazyFree start width := by
  induction width generalizing start with
  | zero => rfl
  | succ width ih =>
    have tail := ih (start := start + 1#64) same.rest
    simp only [Memory.allNoLazyFree, tail, Memory.isLazyFree, same.first]

theorem CellsAgree.canRead {m n : Memory} {start : Addr} {width : Nat}
    (same : CellsAgree m n start width) : m.canRead start width = n.canRead start width := by
  unfold Memory.canRead
  rw [same.allPerm, same.noLazy]

theorem CellsAgree.canWrite {m n : Memory} {start : Addr} {width : Nat}
    (same : CellsAgree m n start width) : m.canWrite start width = n.canWrite start width :=
  same.allPerm _

theorem CellsAgree.canExec {m n : Memory} {start : Addr} {width : Nat}
    (same : CellsAgree m n start width) : m.canExec start width = n.canExec start width :=
  same.allPerm _

theorem CellsAgree.read16 {m n : Memory} {start : Addr}
    (same : CellsAgree m n start 2) : m.read16 start = n.read16 start := by
  have last := same 1 (by decide)
  simp only [Memory.read16, Memory.read8, BitVec.add_zero, same.first, last]

theorem WriteSpan.agree {m n : Memory} {dest start : Addr} {bytes : List UInt8} {width : Nat}
    (written : WriteSpan m n dest bytes)
    (apart : ∀ i < width, ∀ k < bytes.length, start + BitVec.ofNat 64 i ≠ dest + BitVec.ofNat 64 k) :
    CellsAgree n m start width :=
  fun i range => written.outside _ (apart i range)

theorem WriteSpan.loaded {m n : Memory} {base dest : Addr} {bytes : List UInt8}
    (written : WriteSpan m n dest bytes) (loaded : HasImage base m)
    (separated : ∀ i < bytes.length, OutsideCode base (dest + BitVec.ofNat 64 i)) :
    HasImage base n := by
  intro i
  obtain ⟨alignment, permitted, code⟩ := loaded i
  have same : CellsAgree n m (base + BitVec.ofNat 64 (4 * i.val)) 4 :=
    written.agree (fun j hj k hk => separated k hk i j hj)
  exact ⟨alignment, same.canExec.trans permitted,
    (SnappyProofs.ARM64Memory.read32_eq_of_cells _ _ _ same).trans code⟩

/-- The stated source/table extents remain valid after a disjoint
output write, including the exact table's earlier-candidate invariant. -/
theorem WriteSpan.probe {m n : Memory} {base dest src table : Addr} {bytes : List UInt8}
    {size slots prior : Nat} (written : WriteSpan m n dest bytes)
    (layout : ProbeLayout base m src table size slots) (tab : PriorTable m table slots prior)
    (sourceSafe : ∀ i < size, ∀ k < bytes.length, src + BitVec.ofNat 64 i ≠ dest + BitVec.ofNat 64 k)
    (tableSafe : ∀ i < slots, ∀ j < 2, ∀ k < bytes.length,
      slotAddress table i + BitVec.ofNat 64 j ≠ dest + BitVec.ofNat 64 k) :
    ProbeLayout base n src table size slots ∧ PriorTable n table slots prior := by
  have sourceEq (i : Nat) (fits : i + 4 ≤ size) : CellsAgree n m (src + BitVec.ofNat 64 i) 4 := by
    apply written.agree
    intro j hj k hk
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact sourceSafe (i + j) (by omega) k hk
  have tableEq (i : Nat) (range : i < slots) : CellsAgree n m (slotAddress table i) 2 :=
    written.agree (tableSafe i range)
  refine ⟨⟨fun i ok => (sourceEq i ok).canRead.trans (layout.sourceRead i ok),
    fun i ok => (tableEq i ok).canRead.trans (layout.slotRead i ok),
    fun i ok => (tableEq i ok).canWrite.trans (layout.slotWrite i ok),
    layout.codeSafe, layout.separate⟩, ?_⟩
  intro i range
  unfold candidateAt
  rw [(tableEq i range).read16]
  exact tab i range

end Snappy.CompressBlock.ARM64
