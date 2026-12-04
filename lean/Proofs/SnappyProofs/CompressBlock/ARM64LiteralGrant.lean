import SnappyProofs.CompressBlock.ARM64LiteralWrite
import SnappyProofs.CompressBlock.ARM64OutputExtents
import SnappyProofs.CompressBlock.ARM64SpanFrame
import SnappyProofs.CompressBlock.ARM64Layout

namespace Snappy.CompressBlock.ARM64

open Arm64
open SnappyProofs.ARM64Memory

private theorem headerSize_limit (n : Addr) : (literalHeaderSize n).toNat ≤ 3 := by
  unfold literalHeaderSize
  split
  · decide
  · split <;> decide

private theorem header_permissions (m : Memory) (dst n : Addr) :
    ∀ address, (literalHeaderMemory m dst n).perm address = m.perm address := by
  intro address
  unfold literalHeaderMemory
  split
  · exact write8_perm _ _ _ _
  · unfold longLiteralMem
    split
    · simp only [write8_perm]
    · simp only [Memory.write16, write8_perm]

/-- A nonempty literal fitting the source and output suffixes has all
of the linked opcode-width grants, including the long header and the
transition from 64-bit chunks to residual bytes. -/
theorem literal_grants {base src dst : Addr} {m : Memory} {capacity : Nat} (length : Addr)
    (positive : 0 < length.toNat) (fits : length.toNat ≤ 65536)
    (image : HasImage base m) (writable : OutputExtent base m dst capacity)
    (room : length.toNat + 3 ≤ capacity)
    (readable : ∀ offset width, offset + width ≤ length.toNat →
      m.canRead (src + BitVec.ofNat 64 offset) width = true)
    (separate : ∀ i < length.toNat, ∀ j < capacity,
      src + BitVec.ofNat 64 i ≠ dst + BitVec.ofNat 64 j) :
    LiteralHeaderAccess base m dst (length - 1) ∧
      OutsideCode base (dst + 2#64) ∧
      LiteralLayout base (literalHeaderMemory m dst (length - 1)) src
        (dst + literalHeaderSize (length - 1)) length.toNat := by
  have header : LiteralHeaderAccess base m dst (length - 1) := by
    refine ⟨writable.byte (by omega), ?_, writable.byteOutside (by omega), writable.outside 1 (by omega)⟩
    split <;> exact writable.writable 1 _ (by omega)
  have high := writable.outside 2 (by omega)
  let digits := literalHeaderSize (length - 1)
  have digitCount : digits.toNat ≤ 3 := headerSize_limit _
  have width : digits = BitVec.ofNat 64 digits.toNat := (BitVec.ofNat_toNat 64 digits).symm
  have minus : (length - 1).toNat = length.toNat - 1 :=
    BitVec.toNat_sub_of_le (by change 1 ≤ length.toNat; omega)
  obtain ⟨tag, tagWidth⟩ := literal_header_encoding m dst (length - 1) (by omega)
  have equalWidth : (EthLib.Networking.Snappy.literalHeader ((length - 1).toNat + 1)).length = digits.toNat := by
    have spanCount : (EthLib.Networking.Snappy.literalHeader ((length - 1).toNat + 1)).length ≤ 3 := by
      rw [show (length - 1).toNat + 1 = length.toNat by omega]
      by_cases small : length.toNat - 1 < 60
      · simp [EthLib.Networking.Snappy.literalHeader, small]
      · have h := long_literal_header (length.toNat - 1) (by omega) (by omega)
        rw [show length.toNat - 1 + 1 = length.toNat by omega] at h
        rw [h]
        split <;> simp
    have h := congrArg BitVec.toNat tagWidth
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show
      (EthLib.Networking.Snappy.literalHeader ((length - 1).toNat + 1)).length < 2 ^ 64 by omega)] using h.symm
  let tagged := literalHeaderMemory m dst (length - 1)
  have contents : LiteralLayout base tagged src (dst + digits) length.toNat := by
    constructor
    · exact header_preserves_image image header high
    · intro offset width fit
      have atRead : CellsAgree tagged m (src + BitVec.ofNat 64 offset) width := by
        apply tag.agree
        intro i hi j hj
        rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
        rw [equalWidth] at hj
        exact separate (offset + i) (by omega) j (by omega)
      exact atRead.canRead.trans (readable offset width fit)
    · intro offset bytes fit
      have addr : dst + digits + BitVec.ofNat 64 offset =
          dst + BitVec.ofNat 64 (digits.toNat + offset) := by
        rw [width, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt digits.isLt]
      rw [addr]
      exact (allPerm_eq (header_permissions m dst (length - 1)) _ _ _).trans
        (writable.writable _ _ (by omega))
    · intro i hi j hj
      rw [width, BitVec.add_assoc dst, BitVec.ofNat_add_ofNat]
      exact separate i hi _ (by omega)
    · intro i hi
      rw [width, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact writable.outside _ (by omega)
  exact ⟨header, high, contents⟩

end Snappy.CompressBlock.ARM64
