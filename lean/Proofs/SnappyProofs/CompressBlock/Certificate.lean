import SnappyProofs.CompressBlock.Bound
import SnappyProofs.CompressBlock.EthLib

namespace Snappy.CompressBlock

open EthLib.Networking.Snappy
open EthLib.Networking.Proofs.Snappy.Encode

/-- The bytes already emitted decode to a prefix of the input, with enough
space budget for every following literal and match. -/
structure CertifiedPrefix (input emitted : ByteArray) (position : Nat) : Prop where
  inRange : position ≤ input.size
  reads : Reads input.size emitted.toList [] (input.toList.take position)
  budget : 6 * emitted.size ≤ 7 * position
  tight : 15 * emitted.size ≤ 16 * position

theorem CertifiedPrefix.start (input : ByteArray) : CertifiedPrefix input ByteArray.empty 0 := by
  refine ⟨by omega, ?_, by decide, by decide⟩
  simpa using Reads.nil input.size []

/-- Appending the pending literal followed by a match maintains the
decoding certificate and its output budget. -/
theorem CertifiedPrefix.advance {input emitted : ByteArray} {lo hi offset length : Nat}
    (cert : CertifiedPrefix input emitted lo) (ordered : lo ≤ hi)
    (blockSize : input.size ≤ 2 ^ 32)
    (inRange : hi + length ≤ input.size) (minMatch : 4 ≤ length)
    (positive : 0 < offset) (fitsOffset : offset < copyTwoOffsetBound)
    (priorMatch : offset ≤ hi)
    (matching : ∀ (j : Nat) (_ : hi ≤ j) (_ : j < hi + length)
      (h : j < input.toList.length) (h' : j - offset < input.toList.length),
      input.toList[j] = input.toList[j - offset]) :
    CertifiedPrefix input (emitCopies offset (emitLiteral emitted input lo hi) length) (hi + length) := by
  have hiRange : hi ≤ input.size := by omega
  have finite : hi - lo ≤ 2 ^ 32 := by omega
  refine ⟨inRange, appendCopies_reads (appendLiteral_reads cert.reads ordered hiRange finite)
    positive fitsOffset priorMatch inRange matching, ?_, ?_⟩
  · have budget := cert.budget
    have next := literal_copies_bound emitted input lo hi offset length hiRange minMatch
    omega
  · have budget := cert.tight
    have next := copy_round_fifteen emitted input lo hi offset length hiRange minMatch
    omega

/-- The final literal completes the reference decoding and satisfies the
compressor's public bound. -/
theorem CertifiedPrefix.finish {input emitted : ByteArray} {lo : Nat}
    (cert : CertifiedPrefix input emitted lo) (blockSize : input.size ≤ 2 ^ 32) :
    SnappyReference.blockElementsEncoding input (emitLiteral emitted input lo input.size) := by
  have reads := appendLiteral_reads cert.reads cert.inRange (Nat.le_refl _) (by omega)
  have length : input.toList.length = input.size := by
    rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]
  have full : input.toList.take input.size = input.toList := by rw [← length, List.take_length]
  rw [full] at reads
  exact encoding_of_reads input _ reads (final_literal_bound emitted input lo cert.inRange cert.budget)

end Snappy.CompressBlock
