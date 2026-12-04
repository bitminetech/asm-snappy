import SnappyProofs.CompressBlock.ARM64SmallEncoding

namespace Snappy.CompressBlock.ARM64
open Arm64

private theorem read32_extract (m : Memory) (a : Addr) (i : Nat) (inWord : i < 4) :
    (m.read32 a).extractLsb' (8 * i) 8 = m.read8 (a + BitVec.ofNat 64 i) := by
  obtain h | h | h | h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals subst i
  all_goals unfold Memory.read32
  all_goals bv_normalize

/-- A four-byte hit followed by the verified byte extension proves
every source byte of the emitted copy, including overlapping copies. -/
theorem match_bytes {m : Memory} {src : Addr} {count start candidate extra : Nat}
    (earlier : candidate < start)
    (_fits : start + 4 + extra ≤ count)
    (same : m.read32 (src + BitVec.ofNat 64 start) =
      m.read32 (src + BitVec.ofNat 64 candidate))
    (extension : ∀ j < extra,
      m.read8 (src + BitVec.ofNat 64 (start + 4 + j)) =
        m.read8 (src + BitVec.ofNat 64 (candidate + 4 + j))) :
    ∀ j, start ≤ j → j < start + (4 + extra) →
      ∀ (h : j < (spanBytes m src count).length)
        (h' : j - (start - candidate) < (spanBytes m src count).length),
      (spanBytes m src count)[j] = (spanBytes m src count)[j - (start - candidate)] := by
  intro j active inMatch _ _
  simp only [spanBytes, List.getElem_ofFn]
  congr 1
  by_cases first : j - start < 4
  · have word := congrArg (fun w : BitVec 32 => w.extractLsb' (8 * (j - start)) 8) same
    rw [read32_extract _ _ _ first, read32_extract _ _ _ first,
      BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat] at word
    rwa [show start + (j - start) = j by omega,
      show candidate + (j - start) = j - (start - candidate) by omega] at word
  · have more := extension (j - (start + 4)) (by omega)
    rwa [show start + 4 + (j - (start + 4)) = j by omega,
      show candidate + 4 + (j - (start + 4)) = j - (start - candidate) by omega] at more

end Snappy.CompressBlock.ARM64
