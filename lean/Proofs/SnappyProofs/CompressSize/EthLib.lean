import EthLib.Networking.Proofs.Snappy.CompressSize
import SnappyProofs.CompressSize.Arithmetic
import SnappyReference.Block

namespace Snappy.CompressSize

open EthLib.Networking.Snappy

theorem reference_accepted {count : Nat} (accepted : count < 2 ^ 32) :
    SnappyReference.compressSize count = .ok (24 + 32 + count + count / 6) := by
  have belowLimit : ¬maxUncompressedLength < count := by
    unfold maxUncompressedLength
    omega
  simp [SnappyReference.compressSize, belowLimit, SnappyReference.byteListHeaderSize,
    SnappyReference.blockBound] <;> omega

theorem reference_refused {count : Nat} (tooLarge : 2 ^ 32 ≤ count) :
    SnappyReference.compressSize count = .error .tooLarge := by
  have aboveLimit : maxUncompressedLength < count := by
    unfold maxUncompressedLength
    omega
  simp [SnappyReference.compressSize, aboveLimit]

/-- The unsigned machine-sized result decodes as the accepted Lean reference result. -/
theorem reference_machine_size (count : BitVec 64) (accepted : count.toNat < 2 ^ 32) :
    SnappyReference.compressSize count.toNat = .ok (count / 6 + count + 56).toNat := by
  rw [machine_size count accepted]
  exact reference_accepted accepted

/-- A successful sizing call provides a ByteList header and sufficient room
for the original pinned ETHLIB block encoder's output. -/
theorem reference_capacity (input : ByteArray) {capacity : Nat}
    (success : SnappyReference.compressSize input.size = .ok capacity) :
    24 + (compress input).size ≤ capacity := by
  by_cases accepted : input.size < 2 ^ 32
  · rw [reference_accepted accepted] at success
    cases success
    have bound := EthLib.Networking.Proofs.Snappy.CompressSize.size_compress_le input
    omega
  · rw [reference_refused (by omega)] at success
    cases success

end Snappy.CompressSize
