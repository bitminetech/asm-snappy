import SnappyProofs.CompressBlock.ARM64Prefix
import SnappyProofs.ARM64Memory

namespace Snappy.CompressBlock.ARM64

open Arm64
open SnappyProofs.ARM64Memory

/-- A writable byte is outside all four-byte instruction fetches. -/
def OutsideCode (base dest : Addr) : Prop :=
  ∀ (site : Fin Image.arm64Words.length) (i : Nat), i < 4 →
    base + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 i ≠ dest

theorem read_byte_outside (mem : Memory) (readAt writeAt : Addr) (b : BitVec 8)
    (outside : readAt ≠ writeAt) :
    (mem.write8 writeAt b).read8 readAt = mem.read8 readAt := by
  simp [Memory.read8, Memory.write8, outside]

theorem write_byte_preserves_image {base dest : Addr} {mem : Memory} {b : BitVec 8}
    (loaded : HasImage base mem) (outside : OutsideCode base dest) :
    HasImage base (mem.write8 dest b) := by
  intro i
  obtain ⟨align, perm, word⟩ := loaded i
  refine ⟨align, ?_, ?_⟩
  · exact (allPerm_eq (fun a => write8_perm mem dest a b) _ _ _).trans perm
  · have cell (j : Nat) (small : j < 4) := read_byte_outside mem _ dest b (outside i j small)
    simp only [Memory.read32, cell 0 (by decide), cell 1 (by decide),
      cell 2 (by decide), cell 3 (by decide)]
    exact word

theorem write_byte_readable (mem : Memory) (readAt writeAt : Addr) (b : BitVec 8)
    (outside : readAt ≠ writeAt) :
    (mem.write8 writeAt b).canRead readAt 1 = mem.canRead readAt 1 := by
  have noLazy : (mem.write8 writeAt b).allNoLazyFree readAt 1 = mem.allNoLazyFree readAt 1 := by
    simp [Memory.allNoLazyFree, Memory.isLazyFree, Memory.write8, outside]
  unfold Memory.canRead
  rw [allPerm_eq (fun a => write8_perm mem writeAt a b), noLazy]

theorem write_byte_writable (mem : Memory) (dest writeAt : Addr) (b : BitVec 8) :
    (mem.write8 writeAt b).canWrite dest 1 = mem.canWrite dest 1 :=
  allPerm_eq (fun a => write8_perm mem writeAt a b) _ _ _


set_option maxHeartbeats 1000000 in
theorem write_word_preserves_image {base dest : Addr} {mem : Memory} {v : BitVec 64}
    (loaded : HasImage base mem)
    (outside : ∀ k < 8, OutsideCode base (dest + BitVec.ofNat 64 k)) :
    HasImage base (mem.write64 dest v) := by
  intro i
  obtain ⟨align, perm, word⟩ := loaded i
  refine ⟨align, (write64_canExec mem dest v _ _).trans perm, ?_⟩
  let address := base + BitVec.ofNat 64 (4 * i.val)
  have cell (j : Nat) (small : j < 4) :
      (mem.write64 dest v).read8 (address + BitVec.ofNat 64 j) =
        mem.read8 (address + BitVec.ofNat 64 j) := by
    unfold Memory.read8
    rw [write64_cells_outside mem dest (address + BitVec.ofNat 64 j) v]
    exact fun k fit => outside k fit i j small
  change (mem.write64 dest v).read32 address = _
  have equality : (mem.write64 dest v).read32 address = mem.read32 address := by
    have h0 : (mem.write64 dest v).read8 (address + 0#64) = mem.read8 (address + 0#64) :=
      cell 0 (by decide)
    have h1 : (mem.write64 dest v).read8 (address + 1#64) = mem.read8 (address + 1#64) :=
      cell 1 (by decide)
    have h2 : (mem.write64 dest v).read8 (address + 2#64) = mem.read8 (address + 2#64) :=
      cell 2 (by decide)
    have h3 : (mem.write64 dest v).read8 (address + 3#64) = mem.read8 (address + 3#64) :=
      cell 3 (by decide)
    unfold Memory.read32
    rw [h0, h1, h2, h3]
  exact equality.trans word

end Snappy.CompressBlock.ARM64
