import SnappyProofs.FrameCompress.EthLibStream
import EthLib.Base.Proofs.ByteList

namespace Snappy.FrameCompress

open EthLib.Networking.Snappy
open EthLib.Networking.Encoding.Varint

/-- For a native frame chunk the largest length is 65536, so three
seven-bit groups cover every legal uncompressed size. -/
def preamble (count : Nat) : List UInt8 := encodeAux count 3

private theorem byteNat (value : Nat) (fits : value < 256) : (UInt8.ofNat value).toNat = value := by
  simp [Nat.mod_eq_of_lt fits]

private theorem preamble_cases (count : Nat) (fits : count ≤ 65536) :
    preamble count = if count < 128 then [UInt8.ofNat count]
      else if count / 128 < 128 then [UInt8.ofNat (count % 128 + 128), UInt8.ofNat (count / 128)]
      else [UInt8.ofNat (count % 128 + 128), UInt8.ofNat ((count / 128) % 128 + 128),
        UInt8.ofNat (count / 16384)] := by
  have top : count / 16384 < 128 := by omega
  have quotient : count / 128 / 128 = count / 16384 := by omega
  by_cases first : count < 128
  · simp [preamble, encodeAux, groupSize, payloadBits, first]
  · by_cases second : count / 128 < 128
    · simp [preamble, encodeAux, groupSize, continuation, payloadBits, first, second]
    · simp [preamble, encodeAux, groupSize, continuation, payloadBits, first, second, top, quotient]

theorem preamble_size (count : Nat) (fits : count ≤ 65536) : (preamble count).length ≤ 3 := by
  rw [preamble_cases count fits]
  split
  · simp only [List.length_cons, List.length_nil]; omega
  · split <;> simp only [List.length_cons, List.length_nil] <;> omega

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem preamble_read (count : Nat) (fits : count ≤ 65536) (elements : List UInt8) :
    readPreamble (preamble count ++ elements) = .ok (count, elements) := by
  rw [preamble_cases count fits]
  have shape : count ≤ maxUncompressedLength := by
    change count ≤ 4294967295
    omega
  have low : (count % 128 + 128) % 256 = count % 128 + 128 := Nat.mod_eq_of_lt (by omega)
  have middle : (count / 128 % 128 + 128) % 256 = count / 128 % 128 + 128 := Nat.mod_eq_of_lt (by omega)
  by_cases first : count < 128
  · have value := byteNat count (by omega)
    simp [first, readPreamble, preambleMaxLength, continuation, groupSize, payloadBits,
      List.findIdx, List.findIdx.go, valueOf, value, Nat.mod_eq_of_lt first, Nat.not_lt_of_ge shape]
  · by_cases second : count / 128 < 128
    · have value := byteNat (count / 128) (by omega)
      have lower : ¬count % 128 + 128 < 128 := by omega
      have digits : count % 128 + 128 * (count / 128) = count := by omega
      simp [first, second, readPreamble, preambleMaxLength, continuation, groupSize, payloadBits,
        List.findIdx, List.findIdx.go, valueOf, value, low, lower, Nat.mod_eq_of_lt second,
        digits, Nat.not_lt_of_ge shape]
    · have value := byteNat (count / 16384) (by omega)
      have lower : ¬count % 128 + 128 < 128 := by omega
      have mid : ¬count / 128 % 128 + 128 < 128 := by omega
      have highest : count / 16384 < 128 := by omega
      have digits : count % 128 +
          128 * (count / 128 % 128 + 128 * (count / 16384)) = count := by omega
      simp [first, second, readPreamble, preambleMaxLength, continuation, groupSize, payloadBits,
        List.findIdx, List.findIdx.go, valueOf, value, low, middle, lower, mid, highest,
        Nat.mod_eq_of_lt highest, digits, Nat.not_lt_of_ge shape]

theorem block_with_preamble {input elements : ByteArray} (fits : input.size ≤ maxChunkLength)
    (encoded : SnappyReference.blockElementsEncoding input elements) :
    BlockEncoding input.toList (preamble input.size ++ elements.toList) := by
  have header := preamble_read input.size fits elements.toList
  have encoded' : SnappyReference.uncompressBlock elements.toList input.size = .ok input := encoded.2
  refine ⟨⟨elements.toList, ?_⟩, ?_⟩
  · have size : input.toList.length = input.size := by
      rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]
    rw [size]
    exact header
  · unfold decompressList decompressToArray
    rw [header]
    unfold SnappyReference.uncompressBlock at encoded'
    cases result : decompressElements input.size elements.toList ByteArray.empty elements.toList.length with
    | error reason =>
      rw [result] at encoded'
      contradiction
    | ok output =>
      rw [result] at encoded'
      have same : (if output.size == input.size then Except.ok output else Except.error SnappyReference.Refusal.corrupt)
          = .ok input := encoded'
      by_cases size : output.size = input.size
      · simp [size] at same ⊢
        subst output
        rw [result]
        simp [Except.map, EthLib.Base.toList_eq_data_toList]
      · simp [size] at same

end Snappy.FrameCompress
