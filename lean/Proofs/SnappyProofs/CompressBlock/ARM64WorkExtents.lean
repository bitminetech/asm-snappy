import SnappyProofs.CompressBlock.ARM64LayoutSpec
import SnappyProofs.CompressBlock.ARM64InitialSearch

namespace Snappy.CompressBlock.ARM64

open Arm64
open SnappyProofs.ARM64Memory

theorem WorkExtents.probes {base src table : Addr} {m : Memory} {length slots rows : Nat}
    (layout : WorkExtents base m src table length) (cap : slots ≤ 16384) (cover : slots = 8 * rows) :
    ProbeLayout base (zeroTableMemory m table rows) src table length slots := by
  refine ⟨fun i hi => zeroes_keep_read (layout.source i 4 hi), ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact zeroes_enable_read (by omega) (layout.scratchRead (2 * i) 2 (by omega))
  · intro i hi
    exact zeroes_keep_write (layout.scratchWrite (2 * i) 2 (by omega))
  · intro i hi j hj
    unfold slotAddress
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact layout.scratchCode (2 * i + j) (by omega)
  · intro i hi j hj k hk
    unfold slotAddress
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact layout.separate i hi (2 * j + k) (by omega)

private theorem zero_pair_perm (mem : Memory) (dst atAddr : Addr) (width : Nat) :
    (zeroPairMemory mem dst).canWrite atAddr width = mem.canWrite atAddr width := by
  unfold zeroPairMemory
  rw [write64_canWrite, write64_canWrite]

private theorem zero_rows_access {base dst : Addr} {m : Memory} {rows : Nat}
    (loaded : HasImage base m)
    (writable : ∀ offset size, offset + size ≤ 16 * rows →
      m.canWrite (dst + BitVec.ofNat 64 offset) size = true)
    (safe : ∀ offset < 16 * rows, OutsideCode base (dst + BitVec.ofNat 64 offset)) :
    TableInitAccess base m dst rows := by
  induction rows generalizing m dst with
  | zero => exact loaded
  | succ rows ih =>
    have codeA : ∀ k < 8, OutsideCode base (dst + BitVec.ofNat 64 k) :=
      fun k hk => safe k (by omega)
    have codeB : ∀ k < 8, OutsideCode base (dst + 8#64 + BitVec.ofNat 64 k) := by
      intro k hk
      change OutsideCode base (dst + BitVec.ofNat 64 8 + BitVec.ofNat 64 k)
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact safe (8 + k) (by omega)
    have keep : HasImage base (zeroPairMemory m dst) :=
      write_word_preserves_image (write_word_preserves_image loaded codeA) codeB
    refine ⟨loaded, ?_, writable 8 8 (by omega), ih keep ?_ ?_⟩
    · simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using writable 0 8 (by omega)
    · intro offset bytes fits
      rw [zero_pair_perm]
      change m.canWrite (dst + BitVec.ofNat 64 16 + BitVec.ofNat 64 offset) bytes = true
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact writable (16 + offset) bytes (by omega)
    · intro offset fits
      change OutsideCode base (dst + BitVec.ofNat 64 16 + BitVec.ofNat 64 offset)
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact safe (16 + offset) (by omega)

theorem WorkExtents.initialize {base src table : Addr} {m : Memory} {length rows : Nat}
    (layout : WorkExtents base m src table length) (loaded : HasImage base m) (cap : rows ≤ 2048) :
    TableInitAccess base m table rows :=
  zero_rows_access loaded (fun offset width h => layout.scratchWrite offset width (by omega))
    (fun offset h => layout.scratchCode offset (by omega))

end Snappy.CompressBlock.ARM64
