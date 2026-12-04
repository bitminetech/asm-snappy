import SnappyProofs.FrameUncompress.RISCV64BlockLayout

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.ReadLength.RISCV64 (Region containsOffset)
open Snappy.Crc32c.RISCV64 (Site LoadedSite)

private theorem blockSiteBound (row : Site) (known : row ∈ Snappy.UncompressBlock.RISCV64.sites) :
    row.offset + (match row.encoding with | .compressed _ => 2 | .base _ => 4) ≤ 302 := by
  have static : ∀ i : Fin Snappy.UncompressBlock.RISCV64.sites.length,
      let row := Snappy.UncompressBlock.RISCV64.sites[i.val]
      row.offset + (match row.encoding with | .compressed _ => 2 | .base _ => 4) ≤ 302 := by decide +kernel
  obtain ⟨i, bound, same⟩ := List.getElem_of_mem known
  exact same ▸ static ⟨i, bound⟩

theorem blockImageLoaded {start : Invocation} (entry : Entry start) (cursor : Cursor start) (row : Site)
    (known : row ∈ Snappy.UncompressBlock.RISCV64.sites) :
    LoadedSite cursor.memory (blockBase start.place.code + BitVec.ofNat 64 row.offset) row := by
  let base := blockBase start.place.code
  let exe : Region := ⟨base, 304⟩
  have executable : exe ∈ start.place.executable := by simp [exe, base, Placement.executable]
  have checked := entryExecutable entry executable
  have original := entry.blockImage row known
  have fits := blockSiteBound row known
  have cells (i : Nat) (small : i < (match row.encoding with | .compressed _ => 2 | .base _ => 4)) :
      cursor.memory.cells (base + BitVec.ofNat 64 row.offset + BitVec.ofNat 64 i) =
        start.memory.cells (base + BitVec.ofNat 64 row.offset + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact borrowedCells entry cursor (List.mem_append_left _ executable)
      (containsOffset checked (offset := row.offset + i) (width := 1) (by change _ ≤ 304; omega) (by decide))
  unfold LoadedSite at original ⊢
  cases shape : row.encoding with
  | compressed word =>
    rw [shape] at original
    have same0 := cells 0 (by rw [shape]; change 0 < 2; decide)
    have same1 := cells 1 (by rw [shape]; change 1 < 2; decide)
    change cursor.memory.cells (base + BitVec.ofNat 64 row.offset + 0#64) =
      start.memory.cells (base + BitVec.ofNat 64 row.offset + 0#64) at same0
    change cursor.memory.cells (base + BitVec.ofNat 64 row.offset + 1#64) =
      start.memory.cells (base + BitVec.ofNat 64 row.offset + 1#64) at same1
    change cursor.memory.read16 (base + BitVec.ofNat 64 row.offset) = _
    unfold Arm64.Memory.read16 Arm64.Memory.read8
    rw [same0, same1]
    exact original
  | base word =>
    rw [shape] at original
    exact (read32_eq_of_cells _ _ _ (fun i hi => cells i (by rwa [shape]))).trans original

end Snappy.FrameUncompress.RISCV64
