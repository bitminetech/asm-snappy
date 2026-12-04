import SnappyReference.Block
import EthLib.Base.Proofs.ByteList

namespace Snappy.GetUncompressedLength

open EthLib.Networking.Snappy

/-- The length reader and the public wrapper observe the same preamble result.
The wrapper's upstream reference extracts a five-byte window. -/
theorem reference_length (input : ByteArray) :
    (SnappyReference.getUncompressedLength input).toOption =
      (SnappyReference.readLength input.toList).map Prod.fst := by
  have bytes : (input.extract 0 preambleMaxLength).toList =
      input.toList.take preambleMaxLength := by
    rw [EthLib.Base.toList_eq_data_toList, EthLib.Base.toList_eq_data_toList,
      ByteArray.data_extract, Array.toList_extract]
    simp [List.extract]
  unfold SnappyReference.getUncompressedLength declaredLength SnappyReference.readLength
  rw [bytes]
  simp only [readPreamble, List.take_take, Nat.min_self]
  split
  next terminates =>
    have fits : (input.toList.take preambleMaxLength).findIdx
        (·.toNat < EthLib.Networking.Encoding.Varint.continuation) + 1 ≤ preambleMaxLength := by
      have bound := List.length_take_le preambleMaxLength input.toList
      omega
    rw [Nat.min_eq_left fits]
    split <;> rfl
  next =>
    split <;> split <;> rfl

end Snappy.GetUncompressedLength
