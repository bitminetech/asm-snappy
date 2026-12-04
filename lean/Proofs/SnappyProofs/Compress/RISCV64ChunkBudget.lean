import SnappyProofs.Compress.RISCV64ChunkGate
import SnappyProofs.Compress.ARM64Budget

namespace Snappy.Compress.RISCV64

def intermediateBudget (processed : Nat) : Nat :=
  processed + processed / 15 + processed / 65536 + 5

def countChunks (n : Nat) : Nat := (n + 65535) / 65536

theorem chunkRoom {p : Placement} {processed written : Nat}
    (bound : written ≤ intermediateBudget processed) (processedFits : processed ≤ p.bytes.length)
    (capacity : requiredCapacity p ≤ p.outputCapacity) :
    written + (3 + chunkSize p processed + chunkSize p processed / 6) ≤ p.outputCapacity - 24 := by
  have ceiling : processed + chunkSize p processed ≤ p.bytes.length := by
    unfold chunkSize
    omega
  have room := Snappy.Compress.ARM64.next_chunk_room ceiling bound
  unfold requiredCapacity at capacity
  unfold SnappyReference.blockBound at room
  omega

theorem retainedBudget {p : Placement} {processed written emitted : Nat}
    (left : processed < p.bytes.length)
    (prior : written ≤ intermediateBudget processed)
    (bound : emitted ≤ chunkSize p processed + chunkSize p processed / 15 + 1)
    (nextNotDone : processed + chunkSize p processed < p.bytes.length) :
    written + emitted ≤ intermediateBudget (processed + chunkSize p processed) := by
  have full : chunkSize p processed = 65536 := by
    unfold chunkSize at nextNotDone ⊢
    omega
  rw [full] at bound ⊢
  exact Snappy.Compress.ARM64.full_chunk_preserves_budget prior bound

theorem finalBudget {p : Placement} {processed written emitted : Nat}
    (partition : processed + chunkSize p processed = p.bytes.length)
    (prior : written ≤ intermediateBudget processed)
    (bound : emitted ≤ chunkSize p processed + chunkSize p processed / 15 + 1) :
    written + emitted ≤ SnappyReference.blockBound p.bytes.length :=
  Snappy.Compress.ARM64.final_wrapper_size partition prior bound

theorem chunkCountDecreases {p : Placement} {processed : Nat}
    (behind : processed < p.bytes.length) :
    countChunks (p.bytes.length - (processed + chunkSize p processed)) + 1 =
      countChunks (p.bytes.length - processed) := by
  unfold countChunks chunkSize
  by_cases short : p.bytes.length - processed < 65536
  · rw [Nat.min_eq_left (by omega)]
    omega
  · rw [Nat.min_eq_right (by omega)]
    omega

end Snappy.Compress.RISCV64
