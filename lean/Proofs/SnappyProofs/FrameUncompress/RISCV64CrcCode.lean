import SnappyProofs.FrameUncompress.RISCV64Scope
import SnappyProofs.Crc32c.RISCV64Call

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.ReadLength.RISCV64 (Region containsOffset separatedPoint)
open Snappy.Crc32c.RISCV64 (Site LoadedSite CallCode CodeOutputDisjoint)

private theorem rowGeometry (row : Site) (mem : row ∈ Snappy.Crc32c.RISCV64.sites) :
    row.offset % 2 = 0 ∧ row.offset + (match row.encoding with | .compressed _ => 2 | .base _ => 4) ≤ 98 := by
  have check : ∀ i : Fin Snappy.Crc32c.RISCV64.sites.length,
      let row := Snappy.Crc32c.RISCV64.sites[i.val]
      row.offset % 2 = 0 ∧ row.offset + (match row.encoding with | .compressed _ => 2 | .base _ => 4) ≤ 98 :=
    by decide +kernel
  obtain ⟨i, valid, same⟩ := List.getElem_of_mem mem
  exact same ▸ check ⟨i, valid⟩

theorem crcAddressEven {start : Invocation} (entry : Entry start) {offset : Nat} (even : offset % 2 = 0) :
    Sail.BitVec.access (crcBase start.place.code + BitVec.ofNat 64 offset) 0 = 0#1 := by
  have base : crcBase start.place.code = start.place.code + BitVec.ofNat 64 (2^64 - 2192) := by
    change start.place.code - 2192#64 = start.place.code + (-2192#64)
    bv_omega
  rw [base, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offsetEven entry (by omega)

theorem crcCode {start : Invocation} (entry : Entry start) (cursor : Cursor start) :
    CallCode cursor.machine cursor.memory (crcBase start.place.code) := by
  let base := crcBase start.place.code
  let exe : Region := ⟨base, 100⟩
  have executable : exe ∈ start.place.executable := by simp [exe, base, Placement.executable]
  have checked := entryExecutable entry executable
  have valid : start.place.crcCode.valid := by
    change base.toNat + 98 ≤ 2^64
    change base.toNat + 100 ≤ 2^64 at checked
    omega
  refine ⟨?_, fun row known => crcAddressEven entry (rowGeometry row known).1, ?_⟩
  · intro row known
    have original := entry.crcImage row known
    have fits := (rowGeometry row known).2
    have cells (i : Nat) (small : i < (match row.encoding with | .compressed _ => 2 | .base _ => 4)) :
        cursor.memory.cells (base + BitVec.ofNat 64 row.offset + BitVec.ofNat 64 i) =
          start.memory.cells (base + BitVec.ofNat 64 row.offset + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact borrowedCells entry cursor (List.mem_append_left _ executable)
        (containsOffset checked (offset := row.offset + i) (width := 1) (by change _ ≤ 100; omega) (by decide))
    unfold LoadedSite at original ⊢
    cases shape : row.encoding with
    | compressed word =>
      rw [shape] at original
      have same0 := cells 0 (by rw [shape]; change 0 < 2; decide)
      have same1 := cells 1 (by rw [shape]; change 1 < 2; decide)
      change cursor.memory.cells (crcBase start.place.code + BitVec.ofNat 64 row.offset + 0#64) =
        start.memory.cells (crcBase start.place.code + BitVec.ofNat 64 row.offset + 0#64) at same0
      change cursor.memory.cells (crcBase start.place.code + BitVec.ofNat 64 row.offset + 1#64) =
        start.memory.cells (crcBase start.place.code + BitVec.ofNat 64 row.offset + 1#64) at same1
      change cursor.memory.read16 _ = _
      unfold Arm64.Memory.read16 Arm64.Memory.read8
      rw [same0, same1]
      exact original
    | base word =>
      rw [shape] at original
      exact (read32_eq_of_cells _ _ _ (fun i hi => cells i (by rwa [shape]))).trans original
  · intro state system row known
    have geometry := rowGeometry row known
    have fits : start.place.crcCode.contains (base + BitVec.ofNat 64 row.offset) 1 :=
      containsOffset valid (offset := row.offset) (width := 1) (by
        change row.offset + 1 ≤ 98
        have h := geometry.2
        cases shape : row.encoding <;> rw [shape] at h
        · change row.offset + 2 ≤ 98 at h
          omega
        · change row.offset + 4 ≤ 98 at h
          omega) (by decide)
    exact entry.grants.crcFetch state cursor.memory _ (cursor.system.trans system) cursor.grantsStable
      fits (crcAddressEven entry geometry.1)

theorem crcOutputSeparate {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (sp : cursor.cpu.reg 2 = start.place.stack) :
    CodeOutputDisjoint (crcBase start.place.code) (stackSlot start.place 10) := by
  let exe : Region := ⟨crcBase start.place.code, 100⟩
  have executable : exe ∈ start.place.executable := by simp [exe, Placement.executable]
  have checked := entryExecutable entry executable
  have frame : start.place.frame ∈ start.place.mutable := by simp [Placement.mutable]
  obtain ⟨_, room, _⟩ := stackRowAddress entry cursor.cpu sp 10
  intro address img i small conflict
  obtain ⟨j, bound, id⟩ := img
  have loaded := containsOffset checked (offset := j) (width := 1) (by change _ ≤ 100; omega) (by decide)
  have stored := (Snappy.GetUncompressedLength.RISCV64.containedAt (entryMutable entry frame) room small).2
  exact separatedPoint (entry.writeSeparate _ frame _ (List.mem_append_left _ executable))
    (conflict.symm ▸ stored) (id.symm ▸ loaded)

end Snappy.FrameUncompress.RISCV64
