import SnappyProofs.CompressBlock.Bound

namespace Snappy.Compress.ARM64

theorem next_chunk_room {input consumed chunk written : Nat}
    (available : consumed + chunk ≤ input)
    (already : written ≤ consumed + consumed / 15 + consumed / 65536 + 5) :
    written + (chunk + chunk / 6 + 3) ≤ SnappyReference.blockBound input := by
  have allowance : consumed / 15 + consumed / 65536 ≤ consumed / 6 := by omega
  have distributed : consumed / 6 + chunk / 6 ≤ (consumed + chunk) / 6 := by omega
  have remaining : (consumed + chunk) / 6 ≤ input / 6 := Nat.div_le_div_right available
  unfold SnappyReference.blockBound
  omega

theorem full_chunk_preserves_budget {consumed written extra : Nat}
    (already : written ≤ consumed + consumed / 15 + consumed / 65536 + 5)
    (chunk : extra ≤ 65536 + 65536 / 15 + 1) :
    written + extra ≤ (consumed + 65536) + (consumed + 65536) / 15 +
      (consumed + 65536) / 65536 + 5 := by
  omega

theorem final_wrapper_size {input consumed chunk written extra : Nat}
    (partitions : consumed + chunk = input)
    (already : written ≤ consumed + consumed / 15 + consumed / 65536 + 5)
    (last : extra ≤ chunk + chunk / 15 + 1) :
    written + extra ≤ SnappyReference.blockBound input := by
  have further : extra ≤ chunk + chunk / 6 + 3 := by omega
  exact Nat.le_trans (Nat.add_le_add_left further _) (next_chunk_room (by omega) already)

end Snappy.Compress.ARM64
