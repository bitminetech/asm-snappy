import EthLib.Base.Proofs.ByteList
import EthLib.Networking.Proofs.Snappy.Encode
import SnappyReference.Block

namespace Snappy.CompressBlock

open EthLib.Networking.Snappy
open EthLib.Networking.Proofs.Snappy.Encode

/-- Full semantic certificate for the assembly output, using the pinned
EthLib decoder's compositional element relation. -/
theorem encoding_of_reads (input elements : ByteArray)
    (reads : Reads input.size elements.toList [] input.toList)
    (bounded : elements.size ≤ SnappyReference.blockBound input.size) :
    SnappyReference.blockElementsEncoding input elements := by
  refine ⟨bounded, ?_⟩
  have h := reads []
  simp only [List.append_nil] at h
  have result : decompressElements input.size elements.toList ByteArray.empty
      elements.toList.length = .ok input := by
    have inputList : input.toList.toByteArray = input := by
      rw [EthLib.Base.toList_eq_data_toList]
      exact ByteArray.ext (by simp)
    simpa [decompressElements, inputList] using h
  simp [SnappyReference.uncompressBlock, result, Except.mapError, Bind.bind, Except.bind]

/-- Appending a literal extends the certified decoder output to its
literal end position. -/
theorem appendLiteral_reads {input out : ByteArray} {lo hi : Nat}
    (prior : Reads input.size out.toList [] (input.toList.take lo))
    (ordered : lo ≤ hi) (inRange : hi ≤ input.size) (finite : hi - lo ≤ 2 ^ 32) :
    Reads input.size (emitLiteral out input lo hi).toList [] (input.toList.take hi) := by
  simp only [EthLib.Base.toList_eq_data_toList] at prior ⊢
  rw [toList_emitLiteral out (lo := lo) inRange]
  exact prior.trans (emitLiteral_reads ordered inRange finite inRange)

/-- The emitted copies extend a certified prefix by a contiguous match.
The match premise includes copies that read from the bytes they just wrote. -/
theorem appendCopies_reads {input out : ByteArray} {atPos offset len : Nat}
    (prior : Reads input.size out.toList [] (input.toList.take atPos))
    (positive : 0 < offset) (fits : offset < copyTwoOffsetBound)
    (preceding : offset ≤ atPos) (inRange : atPos + len ≤ input.size)
    (matchBytes : ∀ (j : Nat) (_ : atPos ≤ j) (_ : j < atPos + len)
      (h : j < input.toList.length) (h' : j - offset < input.toList.length),
      input.toList[j] = input.toList[j - offset]) :
    Reads input.size (emitCopies offset out len).toList [] (input.toList.take (atPos + len)) := by
  simp only [EthLib.Base.toList_eq_data_toList] at prior matchBytes ⊢
  rw [toList_emitCopies offset out len]
  exact prior.trans
    (emitCopies_reads positive fits len preceding (by rw [Array.length_toList, ByteArray.size_data]; exact inRange) inRange matchBytes)

end Snappy.CompressBlock
