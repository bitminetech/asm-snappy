import SnappyProofs.CompressBlock.ARM64LiteralGrant
import SnappyProofs.CompressBlock.ARM64PrefixOutput

namespace Snappy.CompressBlock.ARM64

open Arm64 EthLib.Networking.Snappy

/-- The literal site transforms an admitted source slice and output
extent into the exact EthLib element, with every live search register
still available for the next stage. -/
theorem write_literal (site : LiteralSite) {base : Addr} {s : State} {capacity : Nat}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = site.pc base 0)
    (nonempty : (s.readReg64 .x9).toNat < (s.readReg64 .x10).toNat)
    (within : (s.readReg64 .x10).toNat ≤ (s.readReg64 .x4).toNat)
    (bound : (s.readReg64 .x4).toNat ≤ 65536)
    (readable : ∀ i width, i + width ≤ (s.readReg64 .x4).toNat →
      s.mem.canRead (s.readReg64 .x3 + BitVec.ofNat 64 i) width = true)
    (output : OutputExtent base s.mem (s.readReg64 .x5) capacity)
    (room : (s.readReg64 .x10).toNat - (s.readReg64 .x9).toNat + 3 ≤ capacity)
    (separate : ∀ i < (s.readReg64 .x4).toNat, ∀ j < capacity,
      s.readReg64 .x3 + BitVec.ofNat 64 i ≠ s.readReg64 .x5 + BitVec.ofNat 64 j) :
    ∃ t, EmitWithin base s t (15 + 6 * ((s.readReg64 .x10).toNat - (s.readReg64 .x9).toNat)) ∧ t.status = .Running ∧ t.pc = site.pc base 29 ∧
      let bytes := referenceLiteral (spanBytes s.mem (s.readReg64 .x3) (s.readReg64 .x4).toNat).toByteArray
        (s.readReg64 .x9).toNat (s.readReg64 .x10).toNat
      WriteSpan s.mem t.mem (s.readReg64 .x5) bytes ∧
      t.readReg64 .x5 = s.readReg64 .x5 + BitVec.ofNat 64 bytes.length ∧ bytes.length ≤ (s.readReg64 .x10).toNat - (s.readReg64 .x9).toNat + 3 := by
  let length := s.readReg64 .x10 - s.readReg64 .x9
  have len : length.toNat = (s.readReg64 .x10).toNat - (s.readReg64 .x9).toNat :=
    BitVec.toNat_sub_of_le (by change (s.readReg64 .x9).toNat ≤ (s.readReg64 .x10).toNat; omega)
  have start : s.readReg64 .x9 = BitVec.ofNat 64 (s.readReg64 .x9).toNat := by
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have readSlice : ∀ offset width, offset + width ≤ length.toNat →
      s.mem.canRead ((s.readReg64 .x3 + s.readReg64 .x9) + BitVec.ofNat 64 offset) width = true := by
    intro offset width fits
    rw [start, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact readable _ _ (by omega)
  have disjointSlice : ∀ i < length.toNat, ∀ j < capacity,
      (s.readReg64 .x3 + s.readReg64 .x9) + BitVec.ofNat 64 i ≠ s.readReg64 .x5 + BitVec.ofNat 64 j := by
    intro i hi j hj
    rw [start, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact separate _ (by omega) j hj
  have ⟨tag, high, payload⟩ := literal_grants length (by omega) (by omega)
    loaded output (by omega) readSlice disjointSlice
  have fileHeader : (literalHeader length.toNat).length ≤ 3 := by
    by_cases small : length.toNat - 1 < 60
    · simp [literalHeader, small]
    · have h := long_literal_header (length.toNat - 1) (by omega) (by omega)
      rw [show length.toNat - 1 + 1 = length.toNat by omega] at h
      rw [h]
      split <;> simp
  obtain ⟨t, progress, afterPC, live, physical, cursor⟩ :=
    literal_macro_encoding site loaded running pc length rfl (by omega) (by omega) tag high payload.grant
      (fun i hi j hj => disjointSlice i hi j (by omega))
  have same : referenceLiteral (spanBytes s.mem (s.readReg64 .x3) (s.readReg64 .x4).toNat).toByteArray
      (s.readReg64 .x9).toNat (s.readReg64 .x10).toNat =
      literal (spanBytes s.mem (s.readReg64 .x3 + s.readReg64 .x9) length.toNat) := by
    rw [reference_literal_slice _ _ nonempty within, ← len, ← start]
  rw [len] at progress
  refine ⟨t, progress, live, afterPC, ?_⟩
  dsimp only
  rw [same]
  refine ⟨physical, cursor, ?_⟩
  have bytes : (spanBytes s.mem (s.readReg64 .x3 + s.readReg64 .x9) length.toNat).length = length.toNat := by
    simp [spanBytes]
  unfold literal
  rw [List.length_append, bytes]
  omega

end Snappy.CompressBlock.ARM64
