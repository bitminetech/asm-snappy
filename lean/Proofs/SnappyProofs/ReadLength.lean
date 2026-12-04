import SnappyProofs.ReadLength.Schedule
import SnappyReference.Block
import EthLib.Networking.Snappy.Block

namespace Snappy.ReadLength

open EthLib.Networking

private theorem digit_lt (b : UInt8) : b.toNat % 128 < 128 :=
  Nat.mod_lt _ (by decide)

/-- The assembly loop blocks the fifth group before accumulation when it
cannot fit in 32 bits. The source reference checks the equivalent limit after
accumulation. Both reject an unfinished continuation sequence. -/
theorem scan_matches_reference (input : List UInt8) :
    scan 5 0 input = (Snappy.readPreamble input).toOption := by
  unfold Snappy.readPreamble
  simp only [Snappy.preambleMaxLength, Encoding.Varint.continuation,
    Encoding.Varint.groupSize, Encoding.Varint.payloadBits]
  rcases input with _ | ⟨a, rest⟩
  · rfl
  have ha := digit_lt a
  by_cases aLast : a.toNat < 128
  · simp [aLast, scan, List.findIdx_cons, Encoding.Varint.valueOf,
      Snappy.maxUncompressedLength, Encoding.Varint.groupSize, Encoding.Varint.payloadBits]
    split <;> simp_all [Except.toOption] <;> omega
  rcases rest with _ | ⟨b, rest⟩
  · simp [aLast, scan, List.findIdx_cons, Except.toOption]
  have hb := digit_lt b
  by_cases bLast : b.toNat < 128
  · simp [aLast, bLast, scan, List.findIdx_cons, Encoding.Varint.valueOf,
      Snappy.maxUncompressedLength, Encoding.Varint.groupSize, Encoding.Varint.payloadBits]
    split <;> simp_all [Except.toOption] <;> omega
  rcases rest with _ | ⟨c, rest⟩
  · simp [aLast, bLast, scan, List.findIdx_cons, Except.toOption]
  have hc := digit_lt c
  by_cases cLast : c.toNat < 128
  · simp [aLast, bLast, cLast, scan, List.findIdx_cons, Encoding.Varint.valueOf,
      Snappy.maxUncompressedLength, Encoding.Varint.groupSize, Encoding.Varint.payloadBits]
    split <;> simp_all [Except.toOption] <;> omega
  rcases rest with _ | ⟨d, rest⟩
  · simp [aLast, bLast, cLast, scan, List.findIdx_cons, Except.toOption]
  have hd := digit_lt d
  by_cases dLast : d.toNat < 128
  · simp [aLast, bLast, cLast, dLast, scan, List.findIdx_cons, Encoding.Varint.valueOf,
      Snappy.maxUncompressedLength, Encoding.Varint.groupSize, Encoding.Varint.payloadBits]
    split <;> simp_all [Except.toOption] <;> omega
  rcases rest with _ | ⟨e, rest⟩
  · simp [aLast, bLast, cLast, dLast, scan, List.findIdx_cons, Except.toOption]
  by_cases eLast : e.toNat < 128
  · have eDigit : e.toNat % 128 = e.toNat := Nat.mod_eq_of_lt eLast
    simp [aLast, bLast, cLast, dLast, eLast, eDigit, scan, List.findIdx_cons,
      Encoding.Varint.valueOf, Snappy.maxUncompressedLength, Encoding.Varint.groupSize,
      Encoding.Varint.payloadBits]
    split <;> split <;> simp_all [Except.toOption] <;> omega
  · simp [aLast, bLast, cLast, dLast, eLast, scan, List.findIdx_cons]
    split <;> rfl

theorem scan_result (input : List UInt8) :
    (scan 5 0 input).map (fun (n, rest) => (n, input.length - rest.length)) =
      SnappyReference.readLength input := by
  rw [scan_matches_reference]
  rfl

theorem reference_result_invariants {input : List UInt8} {n count : Nat}
    (result : SnappyReference.readLength input = some (n, count)) :
    n < 2 ^ 32 ∧ 1 ≤ count ∧ count ≤ 5 ∧ count ≤ input.length := by
  rw [← scan_result] at result
  cases hs : scan 5 0 input with
  | none => simp [hs] at result
  | some pair =>
    obtain ⟨value, rest⟩ := pair
    simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at result
    obtain ⟨rfl, rfl⟩ := result
    exact scan_invariants hs

end Snappy.ReadLength
