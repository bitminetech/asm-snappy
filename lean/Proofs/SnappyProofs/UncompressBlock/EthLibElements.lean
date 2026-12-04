import SnappyProofs.UncompressBlock.EthLib

namespace Snappy.UncompressBlock

open EthLib.Networking.Snappy

set_option linter.unusedSimpArgs false

def fieldValue (bytes : List UInt8) (width : Nat) : Nat :=
  EthLib.Base.ByteOrder.ofLE (bytes.take width).toArray.toVector

def copyWidth (tag : Nat) : Nat := if tag % 4 = 1 then 1 else if tag % 4 = 2 then 2 else 4
def copyTagLen (tag : Nat) : Nat := if tag % 4 = 1 then 4 + (tag / 4) % 8 else tag / 4 + 1
def copyTagHigh (tag : Nat) : Nat := if tag % 4 = 1 then tag / 32 * 256 else 0

def relativeLiteral (declared : Nat) (out : ByteArray) (bytes : List UInt8)
    (prefixBytes length : Nat) : Option (Nat × ByteArray) :=
  if length ≤ bytes.length ∧ out.size + length ≤ declared then
    some (prefixBytes + length, out ++ (bytes.take length).toByteArray)
  else
    none

def relativeCopy (declared : Nat) (out : ByteArray) (width offset length : Nat) :
    Option (Nat × ByteArray) :=
  if 0 < offset ∧ offset ≤ out.size ∧ out.size + length ≤ declared then
    (copyBytes out offset length).toOption.map (width, ·)
  else
    none

/-- The first element's consumed byte count after its tag and the resulting
output, or corruption. This shares EthLib's byte copy recurrence. -/
def relativeElement (declared : Nat) (tag : UInt8) (rest : List UInt8) (out : ByteArray) :
    Option (Nat × ByteArray) :=
  if tag.toNat % 4 = 0 then
    let upper := tag.toNat / 4
    if upper < 60 then
      relativeLiteral declared out rest 0 (upper + 1)
    else
      let width := upper - 59
      if width ≤ rest.length then
        relativeLiteral declared out (rest.drop width) width (fieldValue rest width + 1)
      else none
  else
    let width := copyWidth tag.toNat
    if width ≤ rest.length then
      relativeCopy declared out width (copyTagHigh tag.toNat + fieldValue rest width) (copyTagLen tag.toNat)
    else none

private theorem decode_relative_literal (declared preceding length : Nat) (out : ByteArray)
    (rest : List UInt8) (fuel : Nat) :
    (if rest.length < length then
      Except.error (.literalPastEnd length rest.length)
    else if declared < out.size + length then
      Except.error (.lengthMismatch declared (out.size + length))
    else decompressElements declared (rest.drop length) (out ++ (rest.take length).toByteArray) fuel).toOption =
    (relativeLiteral declared out rest preceding length).bind
      (fun next => (decompressElements declared (rest.drop length) next.2 fuel).toOption) := by
  by_cases input : rest.length < length
  · have refused : ¬ (length ≤ rest.length ∧ out.size + length ≤ declared) := by omega
    simp [input, relativeLiteral, refused, Except.toOption]
  · by_cases output : declared < out.size + length
    · have refused : ¬ (length ≤ rest.length ∧ out.size + length ≤ declared) := by omega
      simp [input, output, relativeLiteral, refused, Except.toOption]
    · have fits : length ≤ rest.length ∧ out.size + length ≤ declared := by omega
      simp [input, output, relativeLiteral, fits]

private theorem decode_relative_copy (declared width offset length : Nat) (out : ByteArray)
    (rest : List UInt8) (fuel : Nat) (positiveLength : 0 < length) :
    (if offset == 0 then
      Except.error (.copyOffsetZero out.size)
    else if declared < out.size + length then
      Except.error (.lengthMismatch declared (out.size + length))
    else match copyBytes out offset length with
      | .error error => Except.error error
      | .ok output => decompressElements declared (rest.drop width) output fuel).toOption =
    (relativeCopy declared out width offset length).bind
      (fun next => (decompressElements declared (rest.drop next.1) next.2 fuel).toOption) := by
  by_cases zero : offset = 0
  · simp [zero, relativeCopy, Except.toOption]
  · by_cases over : declared < out.size + length
    · have refused : ¬ (0 < offset ∧ offset ≤ out.size ∧ out.size + length ≤ declared) := by omega
      simp [zero, over, relativeCopy, refused, Except.toOption]
    · by_cases fits : offset ≤ out.size
      · have accepted : 0 < offset ∧ offset ≤ out.size ∧ out.size + length ≤ declared := by omega
        obtain ⟨decoded, copied, _⟩ := copyBytes_exact_length out offset length accepted.1 fits
        simp [zero, over, relativeCopy, accepted, copied, Except.toOption]
      · have refused : ¬ (0 < offset ∧ offset ≤ out.size ∧ out.size + length ≤ declared) := by omega
        obtain ⟨remaining, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : length ≠ 0)
        have noPrefix : ¬ max offset 1 ≤ out.size := by omega
        simp [zero, over, relativeCopy, refused, copyBytes, noPrefix, Except.toOption]

/-- Reduce the pinned decoder to its first element and a recursive suffix.
Error payloads are collapsed, matching the assembly call's CORRUPT status. -/
theorem decompressElements_first (declared : Nat) (tag : UInt8) (rest : List UInt8) (out : ByteArray)
    (fuel : Nat) :
    (decompressElements declared (tag :: rest) out (fuel + 1)).toOption =
      (relativeElement declared tag rest out).bind fun next =>
        (decompressElements declared (rest.drop next.1) next.2 fuel).toOption := by
  let t := tag.toNat % 4
  let upper := tag.toNat / 4
  by_cases literal : t = 0
  · have literalBool : (t == 0) = true := by simp [literal]
    simp only [decompressElements, show tag.toNat % 4 = t from rfl, literalBool, ite_true,
      relativeElement, ite_eq_left literal, show tag.toNat / 4 = upper from rfl]
    by_cases small : upper < 60
    · simp only [ite_eq_left small]
      have decoded := decode_relative_literal declared 0 (upper + 1) out rest fuel
      rw [decoded]
      cases result : relativeLiteral declared out rest 0 (upper + 1) with
      | none => rfl
      | some next =>
        unfold relativeLiteral at result
        split at result
        · cases result
          simp
        · contradiction
    · simp only [ite_eq_right small]
      let width := upper - 59
      by_cases fits : width ≤ rest.length
      · have present : ¬ rest.length < width := by omega
        simp only [ite_eq_left fits, ite_eq_right present, show upper - 59 = width from rfl]
        have decoded := decode_relative_literal declared width (fieldValue rest width + 1) out (rest.drop width) fuel
        change (if (rest.drop width).length < fieldValue rest width + 1 then
          Except.error (.literalPastEnd (fieldValue rest width + 1) (rest.drop width).length)
          else if declared < out.size + (fieldValue rest width + 1) then
            Except.error (.lengthMismatch declared (out.size + (fieldValue rest width + 1)))
          else decompressElements declared ((rest.drop width).drop (fieldValue rest width + 1))
            (out ++ ((rest.drop width).take (fieldValue rest width + 1)).toByteArray) fuel).toOption = _
        rw [decoded]
        cases result : relativeLiteral declared out (rest.drop width) width (fieldValue rest width + 1) with
        | none => rfl
        | some next =>
          unfold relativeLiteral at result
          split at result
          · cases result
            simp [List.drop_drop, Nat.add_comm]
          · contradiction
      · have absent : rest.length < width := by omega
        simp [show upper - 59 = width from rfl, absent, fits, Except.toOption]
  · have copyBool : (t == 0) = false := by simp [literal]
    let width := copyWidth tag.toNat
    let len := copyTagLen tag.toNat
    let offset := copyTagHigh tag.toNat + fieldValue rest width
    have widthEq : (if t == 1 then 1 else if t == 2 then 2 else 4) = width := by simp [width, copyWidth, t]
    have lengthEq : (if t == 1 then 4 + upper % 8 else upper + 1) = len := by simp [len, copyTagLen, upper, t]
    have offsetEq : (if t == 1 then upper / 8 * 256 + fieldValue rest 1 else fieldValue rest width) = offset := by
      have high : upper / 8 = tag.toNat / 32 := by simp [upper, Nat.div_div_eq_div_mul]
      by_cases one : tag.toNat % 4 = 1 <;>
        simp [one, offset, copyTagHigh, t, width, copyWidth, high]
    have positive : 0 < len := by unfold len copyTagLen; split <;> omega
    have fieldWidth :
        (if (tag.toNat % 4 == 1) then 1 else if (tag.toNat % 4 == 2) then 2 else 4) = width :=
      widthEq
    have fieldOffset := congrArg (fieldValue rest) fieldWidth
    have branchOffset : (if (t == 1) then upper / 8 * 256 + fieldValue rest 1
        else fieldValue rest (if (tag.toNat % 4 == 1) then 1 else if (tag.toNat % 4 == 2) then 2 else 4)) =
          offset := by rw [fieldOffset, offsetEq]
    have lifted : (if t == 1 then upper / 8 * 256 + EthLib.Base.ByteOrder.ofLE (rest.take 1).toArray.toVector
        else EthLib.Base.ByteOrder.ofLE
          (rest.take (if (tag.toNat % 4 == 1) then 1 else if (tag.toNat % 4 == 2) then 2 else 4)).toArray.toVector) =
          offset := branchOffset
    simp only [decompressElements, show tag.toNat % 4 = t from rfl, copyBool, Bool.false_eq_true,
      ite_false, relativeElement, ite_eq_right literal, show tag.toNat / 4 = upper from rfl,
      widthEq, lengthEq, lifted,
      show copyTagLen tag.toNat = len from rfl]
    by_cases fits : width ≤ rest.length
    · have present : ¬ rest.length < width := by omega
      have fitField : copyWidth tag.toNat ≤ rest.length := fits
      simp only [ite_eq_right present, ite_eq_left fitField]
      exact decode_relative_copy declared width offset len out rest fuel positive
    · have absent : rest.length < width := by omega
      have notFitField : ¬ copyWidth tag.toNat ≤ rest.length := fits
      simp [absent, notFitField, Except.toOption]

end Snappy.UncompressBlock
