import SnappyProofs.UncompressBlock.EthLibElements
import EthLib.Networking.Proofs.Snappy.Block

namespace Snappy.Compress

open EthLib.Networking.Snappy
open EthLib.Networking.Proofs.Snappy.Block
open Snappy.UncompressBlock
  (relativeElement relativeLiteral relativeCopy fieldValue copyWidth copyTagLen copyTagHigh decompressElements_first)

private theorem copy_prefix {out final : ByteArray} (pre : ByteArray) (offset length : Nat)
    (copied : copyBytes out offset length = .ok final) :
    copyBytes (pre ++ out) offset length = .ok (pre ++ final) := by
  induction length generalizing out final with
  | zero =>
    have eq := Except.ok.inj copied
    subst final
    rfl
  | succ length ih =>
    unfold copyBytes at copied ⊢
    split at copied
    next localRoom =>
      have room : max offset 1 ≤ (pre ++ out).size := by rw [ByteArray.size_append]; omega
      rw [dite_eq_left room]
      have location : (pre ++ out).size - max offset 1 = pre.size + (out.size - max offset 1) := by
        rw [ByteArray.size_append]
        omega
      have byte : (pre ++ out)[(pre ++ out).size - max offset 1] = out[out.size - max offset 1] := by
        let leftIdx := (pre ++ out).size - max offset 1
        have crossed : pre.size ≤ leftIdx := by dsimp [leftIdx]; omega
        have same : leftIdx - pre.size = out.size - max offset 1 := by dsimp [leftIdx]; omega
        change (pre ++ out)[leftIdx] = _
        rw [ByteArray.getElem_append_right crossed]
        simp only [same]
      have update : (pre ++ out).push (pre ++ out)[(pre ++ out).size - max offset 1] =
          pre ++ out.push out[out.size - max offset 1] := by
        rw [byte]
        apply ByteArray.ext
        simp only [ByteArray.data_push, ByteArray.data_append, Array.append_push]
      rw [update]
      exact ih copied
    next _ => contradiction

private theorem field_prefix {rest suffix : List UInt8} {width : Nat} (fit : width ≤ rest.length) :
    fieldValue (rest ++ suffix) width = fieldValue rest width := by
  unfold fieldValue
  rw [List.take_append_of_le_length fit]

private theorem extend_literal {declared total prefixBytes length count : Nat} {rest suffix : List UInt8}
    {out final : ByteArray} (pre : ByteArray)
    (room : pre.size + declared ≤ total)
    (decoded : relativeLiteral declared out rest prefixBytes length = some (count, final)) :
    relativeLiteral total (pre ++ out) (rest ++ suffix) prefixBytes length = some (count, pre ++ final) ∧
      count = prefixBytes + length ∧ length ≤ rest.length := by
  unfold relativeLiteral at decoded ⊢
  split at decoded
  next enough =>
    obtain ⟨rfl, rfl⟩ := Option.some.inj decoded
    have wide : length ≤ (rest ++ suffix).length ∧ (pre ++ out).size + length ≤ total := by
      rw [List.length_append, ByteArray.size_append]
      omega
    rw [ite_eq_left wide, List.take_append_of_le_length enough.1, ByteArray.append_assoc]
    exact ⟨rfl, rfl, enough.1⟩
  next _ => contradiction

private theorem extend_copy {declared total width offset len count : Nat} {out final : ByteArray} (pre : ByteArray)
    (room : pre.size + declared ≤ total)
    (decoded : relativeCopy declared out width offset len = some (count, final)) :
    relativeCopy total (pre ++ out) width offset len = some (count, pre ++ final) ∧ count = width := by
  unfold relativeCopy at decoded ⊢
  split at decoded
  next enough =>
    have fits : 0 < offset ∧ offset ≤ (pre ++ out).size ∧ (pre ++ out).size + len ≤ total := by
      rw [ByteArray.size_append]
      exact ⟨enough.1, by omega, by omega⟩
    cases copied : copyBytes out offset len with
    | error error => simp [copied, Except.toOption] at decoded
    | ok next =>
      rw [copied] at decoded
      obtain ⟨rfl, rfl⟩ := Option.some.inj decoded
      rw [ite_eq_left fits, copy_prefix pre offset len copied]
      exact ⟨rfl, rfl⟩
  next _ => contradiction

theorem extend_element {declared total count : Nat} {tag : UInt8} {rest suffix : List UInt8}
    {out final : ByteArray} (pre : ByteArray)
    (room : pre.size + declared ≤ total)
    (decoded : relativeElement declared tag rest out = some (count, final)) :
    relativeElement total tag (rest ++ suffix) (pre ++ out) = some (count, pre ++ final) ∧ count ≤ rest.length := by
  unfold relativeElement at decoded ⊢
  by_cases literal : tag.toNat % 4 = 0
  · simp only [literal, ite_true] at decoded ⊢
    by_cases short : tag.toNat / 4 < 60
    · simp only [short, ite_true] at decoded ⊢
      obtain ⟨done, countEq, enough⟩ := extend_literal (suffix := suffix) pre room decoded
      exact ⟨done, by omega⟩
    · simp only [short, ite_false] at decoded ⊢
      let width := tag.toNat / 4 - 59
      by_cases field : width ≤ rest.length
      · have extended : width ≤ (rest ++ suffix).length := by rw [List.length_append]; omega
        rw [ite_eq_left field] at decoded
        rw [ite_eq_left extended, field_prefix field, List.drop_append_of_le_length field]
        obtain ⟨done, countEq, enough⟩ := extend_literal (suffix := suffix) pre room decoded
        rw [List.length_drop] at enough
        exact ⟨done, by omega⟩
      · rw [ite_eq_right field] at decoded
        contradiction
  · simp only [literal, ite_false] at decoded ⊢
    let width := copyWidth tag.toNat
    by_cases field : width ≤ rest.length
    · have extended : width ≤ (rest ++ suffix).length := by rw [List.length_append]; omega
      rw [ite_eq_left field] at decoded
      rw [ite_eq_left extended, field_prefix field]
      obtain ⟨done, used⟩ := extend_copy pre room decoded
      exact ⟨done, by omega⟩
    · rw [ite_eq_right field] at decoded
      contradiction

/-- A block encoded with its own prefix can be replayed behind previous blocks.
Offsets continue to name the same data, and the supplied suffix starts at
the next element boundary. -/
theorem replay_elements_prefix {declared total localFuel globalFuel : Nat}
    {encoded suffix : List UInt8} {out final : ByteArray} (pre : ByteArray)
    (room : pre.size + declared ≤ total)
    (fuel : localFuel + suffix.length ≤ globalFuel)
    (decoded : (decompressElements declared encoded out localFuel).toOption = some final) :
    (decompressElements total (encoded ++ suffix) (pre ++ out) globalFuel).toOption =
      (decompressElements total suffix (pre ++ final) suffix.length).toOption := by
  induction localFuel generalizing globalFuel encoded out final with
  | zero =>
    cases encoded with
    | nil =>
      have eq : out = final := by simpa [decompressElements, Except.toOption] using decoded
      subst final
      rw [List.nil_append, decompressElements_fuel total suffix (pre ++ out) (by omega)]
    | cons tag rest => simp [decompressElements, Except.toOption] at decoded
  | succ localFuel ih =>
    cases encoded with
    | nil =>
      have eq : out = final := by simpa [decompressElements, Except.toOption] using decoded
      subst final
      rw [List.nil_append, decompressElements_fuel total suffix (pre ++ out) (by omega)]
    | cons tag rest =>
      cases globalFuel with
      | zero => omega
      | succ globalFuel =>
        rw [decompressElements_first] at decoded
        cases step : relativeElement declared tag rest out with
        | none => simp [step] at decoded
        | some next =>
          obtain ⟨used, prefixOut⟩ := next
          obtain ⟨moved, within⟩ := extend_element (suffix := suffix) pre room step
          simp only [step, Option.bind_some] at decoded
          rw [List.cons_append, decompressElements_first, moved, Option.bind_some,
            List.drop_append_of_le_length within]
          exact ih (by omega) decoded

end Snappy.Compress
