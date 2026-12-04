import SnappyProofs.UncompressBlock.X86_64Position
import SnappyProofs.UncompressBlock.EthLibElements
import EthLib.Base.Proofs.ByteOrder

namespace Snappy.UncompressBlock.X86_64

open X86

/-- The pinned model's little-endian read agrees with the EthLib field value
when it reads the declared bytes of the source region. -/
theorem readN_field (memory : Mem) (address : Val) (bytes : List UInt8) (small : bytes.length ≤ 8)
    (view : ∀ index (inside : index < bytes.length),
      memory.read (address + BitVec.ofNat 64 index) = (bytes[index]'inside).toBitVec) :
    (memory.readN address bytes.length).toNat = EthLib.Base.ByteOrder.ofLE bytes.toArray.toVector := by
  rw [EthLib.Base.ByteOrder.ofLE_toVector]
  induction bytes generalizing address with
  | nil => rfl
  | cons head tail ih =>
    have headByte := view 0 (by simp)
    simp only [BitVec.add_zero, List.getElem_cons_zero] at headByte
    have tailBytes (index : Nat) (inside : index < tail.length) :
        memory.read (address + 1#64 + BitVec.ofNat 64 index) = (tail[index]'inside).toBitVec := by
      have byte := view (index + 1) (by simpa using inside)
      rw [BitVec.ofNat_add] at byte
      have addr : address + (BitVec.ofNat 64 index + 1#64) = address + 1#64 + BitVec.ofNat 64 index := by
        ac_rfl
      rw [addr] at byte
      exact byte
    have next := ih (address + 1#64) (by simp only [List.length_cons] at small; omega) tailBytes
    have encoding := EthLib.Base.ByteOrder.ofLE_lt tail.toArray.toVector
    rw [EthLib.Base.ByteOrder.ofLE_toVector] at encoding
    have width : tail.toArray.size ≤ 7 := by simp only [List.length_cons, List.size_toArray] at *; omega
    have limit := Nat.pow_le_pow_right (by decide : 0 < 256) width
    have headFits := head.toBitVec.isLt
    have topFits : (memory.readN (address + 1#64) tail.length).toNat * 256 < 2 ^ 64 := by
      rw [next]
      omega
    rw [List.length_cons, Mem.readN, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
    change (((memory.readN (address + 1#64) tail.length).toNat <<< 8) % 2 ^ 64) |||
      (memory.read address).toNat % 2 ^ 64 = _
    rw [headByte]
    have shift : (memory.readN (address + 1#64) tail.length).toNat <<< 8 < 2 ^ 64 := by
      rw [Nat.shiftLeft_eq]
      exact topFits
    rw [Nat.mod_eq_of_lt shift, Nat.mod_eq_of_lt (by omega : head.toBitVec.toNat < 2 ^ 64)]
    rw [← Nat.shiftLeft_add_eq_or_of_lt headFits, Nat.shiftLeft_eq, next, List.foldr_cons]
    change tail.foldr (fun byte size => byte.toNat + 256 * size) 0 * 256 + head.toNat = _
    ac_rfl

theorem source_field_value {initial : CallState} {current : Cpu} (entry : CallEntry initial)
    (outside : CellsUnchangedOutsideOutput initial.cpu current) {consumed width : Nat}
    (fits : consumed + width ≤ sourceSize initial.cpu) (small : width ≤ 8) :
    (current.mem.readN (sourceBase initial.cpu + BitVec.ofNat 64 consumed) width).toNat =
      fieldValue ((sourceBytes initial.cpu).drop consumed) width := by
  let bytes := ((sourceBytes initial.cpu).drop consumed).take width
  have size : bytes.length = width := by
    simp [bytes, sourceBytes, List.length_take, List.length_drop,
      Nat.min_eq_left (by omega : width ≤ sourceSize initial.cpu - consumed)]
  unfold fieldValue
  change _ = EthLib.Base.ByteOrder.ofLE bytes.toArray.toVector
  rw [← size]
  apply readN_field _ _ bytes (by omega)
  intro index inside
  have valid : consumed + index < sourceSize initial.cpu := by omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [outside.read_eq _ (fun write => entry.outputSeparate _ write (.inr (.inr (.inr (.inl ⟨_, valid, rfl⟩)))))]
  simp [bytes, sourceBytes, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]

end Snappy.UncompressBlock.X86_64
