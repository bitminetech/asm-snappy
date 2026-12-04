import SnappyProofs.UncompressBlock.EthLibElements

namespace Snappy.UncompressBlock

open EthLib.Networking.Snappy

/-- A public element header consists of the tag and the bytes read to
determine a long literal length or copy offset. A truncated field is refused
before any of its bytes are read. -/
structure HeaderObservation where
  tag : UInt8
  fields : List Nat
  next : Option (Nat × Nat)
  deriving DecidableEq

def observeLiteral (declared produced : Nat) (bytes : List UInt8)
    (extra length : Nat) : Option (Nat × Nat) :=
  if length ≤ bytes.length ∧ produced + length ≤ declared then
    some (extra + length, produced + length)
  else none

def observeHeader (declared produced : Nat) (tag : UInt8) (rest : List UInt8) : HeaderObservation :=
  let kind := tag.toNat % 4
  let upper := tag.toNat / 4
  if kind = 0 then
    if upper < 60 then
      ⟨tag, [], observeLiteral declared produced rest 0 (upper + 1)⟩
    else
      let width := upper - 59
      if width ≤ rest.length then
        ⟨tag, (rest.take width).map UInt8.toNat,
          observeLiteral declared produced (rest.drop width) width (fieldValue rest width + 1)⟩
      else ⟨tag, [], none⟩
  else
    let width := copyWidth tag.toNat
    if width ≤ rest.length then
      let field := fieldValue rest width
      let offset := copyTagHigh tag.toNat + field
      let length := copyTagLen tag.toNat
      ⟨tag, [field],
        if 0 < offset ∧ offset ≤ produced ∧ produced + length ≤ declared then
          some (width, produced + length)
        else none⟩
    else ⟨tag, [], none⟩

/-- The projection depends only on encoded metadata and public sizes. It
skips literal bytes and stops at the first refused element. -/
def encodingMetadata (declared : Nat) (input : List UInt8) (produced fuel : Nat) :
    List HeaderObservation :=
  match fuel, input with
  | fuel + 1, tag :: rest =>
    let head := observeHeader declared produced tag rest
    head :: match head.next with
      | none => []
      | some (advance, nextSize) => encodingMetadata declared (rest.drop advance) nextSize fuel
  | _, _ => []

private theorem observe_literal_matches (declared : Nat) (out : ByteArray) (input : List UInt8)
    (extra length : Nat) :
    (relativeLiteral declared out input extra length).map (fun next => (next.1, next.2.size)) =
      observeLiteral declared out.size input extra length := by
  unfold relativeLiteral observeLiteral
  split
  · rename_i valid
    have takeSize : (input.take length).length = length := by
      simp [Nat.min_eq_left valid.1]
    simp [takeSize]
  · rfl

/-- Header observations predict exactly the input advancement and output
size of each successful EthLib element, including overlapping copies. -/
theorem observeHeader_matches (declared : Nat) (out : ByteArray) (tag : UInt8) (rest : List UInt8) :
    (relativeElement declared tag rest out).map (fun next => (next.1, next.2.size)) =
      (observeHeader declared out.size tag rest).next := by
  simp only [relativeElement, observeHeader]
  by_cases literal : tag.toNat % 4 = 0 <;> simp only [literal, ite_true, ite_false]
  · by_cases short : tag.toNat / 4 < 60 <;> simp only [short, ite_true, ite_false]
    · exact observe_literal_matches declared out rest 0 _
    · by_cases fits : tag.toNat / 4 - 59 ≤ rest.length <;> simp only [fits, ite_true, ite_false]
      · exact observe_literal_matches declared out _ _ _
      · rfl
  · by_cases fits : copyWidth tag.toNat ≤ rest.length <;> simp only [fits, ite_true, ite_false]
    · unfold relativeCopy
      split
      · rename_i valid
        obtain ⟨decoded, copy, size⟩ := copyBytes_exact_length out _ (copyTagLen tag.toNat) valid.1 valid.2.1
        simp [copy, Except.toOption, size]
      · simp
    · rfl

end Snappy.UncompressBlock
