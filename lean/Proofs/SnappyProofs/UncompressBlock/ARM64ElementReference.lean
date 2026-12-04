import SnappyProofs.UncompressBlock.ARM64Element
import SnappyProofs.UncompressBlock.EthLibElements

namespace Snappy.UncompressBlock.ARM64

open Arm64
open EthLib.Networking.Snappy

def decodeSuffix (initial : State) (consumed : Nat) (produced : ByteArray) (fuel : Nat) : Option ByteArray :=
  (decompressElements (outputSize initial) ((sourceBytes initial).drop consumed) produced fuel).toOption

private theorem source_length (initial : State) : (sourceBytes initial).length = sourceSize initial := by
  simp [sourceBytes]

theorem source_tag_cons {initial : State} {consumed : Nat} (available : consumed < sourceSize initial) :
    (sourceBytes initial).drop consumed =
      UInt8.ofBitVec (streamTag initial consumed) :: (sourceBytes initial).drop (consumed + 1) := by
  have valid : consumed < (sourceBytes initial).length := by rwa [source_length]
  rw [List.drop_eq_getElem_cons valid]
  simp [sourceBytes, streamTag, List.getElem_map, List.getElem_range]

private theorem literal_coordinates (initial : State) (cursor prior length : Nat)
    (produced : ByteArray) (priorFits : cursor + prior ≤ sourceSize initial) :
    literalAction initial (cursor + prior) produced length =
      (relativeLiteral (outputSize initial) produced ((sourceBytes initial).drop (cursor + prior))
        prior length).map (fun next => (cursor + next.1, next.2)) := by
  have left : (((sourceBytes initial).drop (cursor + prior)).take length).toByteArray =
      literalSlice initial (cursor + prior) length := rfl
  have room : length ≤ ((sourceBytes initial).drop (cursor + prior)).length ↔
      cursor + prior + length ≤ sourceSize initial := by rw [List.length_drop, source_length]; omega
  simp only [literalAction, relativeLiteral, room, left, Nat.add_assoc]
  split <;> rfl

private theorem copy_coordinates (initial : State) (cursor width offset length : Nat)
    (produced : ByteArray) :
    copyAction initial (cursor + width) produced offset length =
      (relativeCopy (outputSize initial) produced width offset length).map
        (fun next => (cursor + next.1, next.2)) := by
  unfold copyAction relativeCopy
  split
  · cases copyBytes produced offset length <;> rfl
  · rfl

theorem element_coordinates {initial : State} {consumed : Nat} {produced : ByteArray}
    (available : consumed < sourceSize initial) :
    let cursor := consumed + 1
    let rest := (sourceBytes initial).drop cursor
    let byte := UInt8.ofBitVec (streamTag initial consumed)
    elementAction initial consumed produced =
      (relativeElement (outputSize initial) byte rest produced).map
        (fun next => (cursor + next.1, next.2)) := by
  dsimp only
  let tag := streamTag initial consumed
  let cursor := consumed + 1
  let rest := (sourceBytes initial).drop cursor
  have restSize : rest.length = sourceSize initial - cursor := by simp [rest, source_length]
  have room (width : Nat) : width ≤ rest.length ↔ cursor + width ≤ sourceSize initial := by
    rw [restSize]
    omega
  have dropAfter (width : Nat) : rest.drop width = (sourceBytes initial).drop (cursor + width) := by
    simp [rest, List.drop_drop, Nat.add_comm]
  have field (width : Nat) : fieldValue rest width = offsetField initial cursor width := rfl
  have tagNat : (UInt8.ofBitVec tag).toNat = tag.toNat := rfl
  unfold elementAction relativeElement
  simp only [show streamTag initial consumed = tag from rfl, tagNat]
  by_cases literal : tag.toNat % 4 = 0
  · rw [ite_eq_left literal, ite_eq_left literal]
    by_cases short : tag.toNat / 4 < 60
    · rw [ite_eq_left short, ite_eq_left short]
      have coordinates := literal_coordinates initial cursor 0 (tag.toNat / 4 + 1) produced (by omega)
      simpa only [Nat.add_zero] using coordinates
    · rw [ite_eq_right short, ite_eq_right short]
      let width := tag.toNat / 4 - 59
      by_cases fits : cursor + width ≤ sourceSize initial
      · rw [ite_eq_left fits, ite_eq_left ((room width).mpr fits), dropAfter, field]
        exact literal_coordinates initial cursor width _ produced fits
      · rw [ite_eq_right fits, ite_eq_right (fun h => fits ((room width).mp h))]
        rfl
  · rw [ite_eq_right literal, ite_eq_right literal]
    let width := copyFieldBytes tag
    have widthEq : copyWidth tag.toNat = width := rfl
    have lengthEq : copyTagLen tag.toNat = copyTagLength tag := rfl
    have highEq : copyTagHigh tag.toNat = copyTagOffsetHigh tag := rfl
    rw [widthEq, lengthEq, highEq, field]
    by_cases fits : cursor + width ≤ sourceSize initial
    · rw [ite_eq_left fits, ite_eq_left ((room width).mpr fits)]
      exact copy_coordinates initial cursor width _ _ produced
    · rw [ite_eq_right fits, ite_eq_right (fun h => fits ((room width).mp h))]
      rfl

theorem decodeSuffix_end {initial : State} {consumed fuel : Nat} {produced : ByteArray}
    (exhausted : consumed = sourceSize initial) :
    decodeSuffix initial consumed produced fuel = some produced := by
  have empty : (sourceBytes initial).drop consumed = [] := List.drop_eq_nil_of_le (by simp [source_length, exhausted])
  simp [decodeSuffix, empty, decompressElements, Except.toOption]

/-- One step of the pinned EthLib parser agrees with the action computed by
the corresponding live instructions. Error payloads are mapped to CORRUPT. -/
theorem decodeSuffix_cons {initial : State} {consumed fuel : Nat} {produced : ByteArray}
    (available : consumed < sourceSize initial) :
    decodeSuffix initial consumed produced (fuel + 1) =
      (elementAction initial consumed produced).bind fun next =>
        decodeSuffix initial next.1 next.2 fuel := by
  unfold decodeSuffix
  rw [source_tag_cons available, decompressElements_first, element_coordinates available]
  cases relativeElement (outputSize initial) (UInt8.ofBitVec (streamTag initial consumed))
      ((sourceBytes initial).drop (consumed + 1)) produced with
  | none => rfl
  | some next => simp [List.drop_drop, Nat.add_comm]

end Snappy.UncompressBlock.ARM64
