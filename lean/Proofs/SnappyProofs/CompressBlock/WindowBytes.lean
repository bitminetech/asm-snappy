import SnappyProofs.CompressBlock.ARM64LiteralBytes

namespace Snappy.CompressBlock.ARM64
open Arm64

private theorem window_extract (word : Addr) (offset : Nat) :
    (word >>> (8 * offset)).truncate 32 = word.extractLsb' (8 * offset) 32 := by
  apply BitVec.eq_of_toNat_eq
  change ((word >>> (8 * offset)).setWidth 32).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat]

/-- A shifted word load contains the same four bytes as an independent
load from the corresponding address inside its eight-byte window. -/
theorem read32_window (m : Memory) (addr : Addr) (offset : Nat) (fits : offset ≤ 4) :
    ((m.read64 addr) >>> (8 * offset)).truncate 32 =
      m.read32 (addr + BitVec.ofNat 64 offset) := by
  rw [window_extract]
  let word := m.read64 addr
  have component (i : Nat) (bound : i < 4) :
      m.read8 (addr + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) =
        word.extractLsb' (8 * (offset + i)) 8 := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, ← read64_extract m addr (offset + i) (by omega)]
  unfold Memory.read32
  change word.extractLsb' (8 * offset) 32 =
    m.read8 (addr + BitVec.ofNat 64 offset + BitVec.ofNat 64 3) ++
    m.read8 (addr + BitVec.ofNat 64 offset + BitVec.ofNat 64 2) ++
    m.read8 (addr + BitVec.ofNat 64 offset + BitVec.ofNat 64 1) ++
    m.read8 (addr + BitVec.ofNat 64 offset + BitVec.ofNat 64 0)
  rw [component 3 (by decide), component 2 (by decide), component 1 (by decide), component 0 (by decide)]
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by omega)]
  rw [Nat.add_zero]

end Snappy.CompressBlock.ARM64
