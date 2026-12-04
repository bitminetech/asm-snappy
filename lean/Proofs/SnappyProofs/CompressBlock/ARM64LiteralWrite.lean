import SnappyProofs.CompressBlock.ARM64LiteralEncoding
import SnappyProofs.CompressBlock.ARM64LiteralMacro

namespace Snappy.CompressBlock.ARM64

open Arm64 EthLib.Networking.Snappy

/-- The literal site emits EthLib's literal element for the pending
source interval, and advances by its exact encoded size. -/
theorem literal_macro_encoding (site : LiteralSite) {base : Addr} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = site.pc base 0)
    (length : Addr) (pending : length = s.readReg64 .x10 - s.readReg64 .x9)
    (positive : 0 < length.toNat) (fits : length.toNat ≤ 65536)
    (header : LiteralHeaderAccess base s.mem (s.readReg64 .x5) (length - 1))
    (outsideHigh : OutsideCode base (s.readReg64 .x5 + 2#64))
    (copy : LiteralPayloadAccess base
      (literalHeaderMemory s.mem (s.readReg64 .x5) (length - 1))
      (s.readReg64 .x3 + s.readReg64 .x9)
      (s.readReg64 .x5 + literalHeaderSize (length - 1)) length.toNat)
    (separate : ∀ i < length.toNat, ∀ j < (literalHeader length.toNat).length + length.toNat,
      (s.readReg64 .x3 + s.readReg64 .x9) + BitVec.ofNat 64 i ≠
        s.readReg64 .x5 + BitVec.ofNat 64 j) :
    ∃ st, EmitWithin base s st (15 + 6 * length.toNat) ∧ st.pc = site.pc base 29 ∧ st.status = .Running ∧
      let bytes := literal (spanBytes s.mem (s.readReg64 .x3 + s.readReg64 .x9) length.toNat)
      WriteSpan s.mem st.mem (s.readReg64 .x5) bytes ∧
      st.readReg64 .x5 = s.readReg64 .x5 + BitVec.ofNat 64 bytes.length := by
  have minus : (length - 1).toNat = length.toNat - 1 :=
    BitVec.toNat_sub_of_le (by change 1 ≤ length.toNat; omega)
  obtain ⟨tag, size⟩ := literal_header_encoding s.mem (s.readReg64 .x5) (length - 1) (by omega)
  rw [show (length - 1).toNat + 1 = length.toNat by omega] at tag size
  obtain ⟨st, progress, pcEnd, live, mem, cursor⟩ := literal_macro_steps site loaded running pc
    (by rwa [← pending]) outsideHigh (by rwa [← pending])
  rw [← pending] at mem cursor progress
  let src := s.readReg64 .x3 + s.readReg64 .x9
  let dst := s.readReg64 .x5
  let headerMem := literalHeaderMemory s.mem dst (length - 1)
  let n := length.toNat
  have payloadDistinct : ∀ i < n, ∀ j < n, src + BitVec.ofNat 64 i ≠
      (dst + literalHeaderSize (length - 1)) + BitVec.ofNat 64 j := by
    intro i hi j hj
    rw [size, BitVec.add_assoc dst, BitVec.ofNat_add_ofNat]
    exact separate i hi _ (by omega)
  have payload := literal_payload_encoding headerMem src (dst + literalHeaderSize (length - 1)) n
    (by omega) payloadDistinct
  have dataPreserved : spanBytes headerMem src n = spanBytes s.mem src n := by
    apply spanBytes_eq_of_cells
    intro i hi
    exact tag.outside _ (fun j hj => separate i hi j (by omega))
  rw [dataPreserved, size] at payload
  have bytesLength : (spanBytes s.mem (s.readReg64 .x3 + s.readReg64 .x9) length.toNat).length = length.toNat := by
    simp [spanBytes]
  have headerRoom : (literalHeader length.toNat).length ≤ 3 := by
    have h := long_literal_header (length.toNat - 1)
    by_cases small : length.toNat - 1 < 60
    · simp [literalHeader, small]
    · have long := h (by omega) (by omega)
      rw [show length.toNat - 1 + 1 = length.toNat by omega] at long
      rw [long]
      split <;> simp
  have complete := tag.append payload (by change (literalHeader length.toNat).length +
    (spanBytes s.mem (s.readReg64 .x3 + s.readReg64 .x9) length.toNat).length ≤ 2 ^ 64; rw [bytesLength]; omega)
  refine ⟨st, progress, pcEnd, live, ?_, ?_⟩
  · unfold literal
    rw [bytesLength, mem, size]
    exact complete
  · unfold literal
    rw [bytesLength, List.length_append, cursor, size, BitVec.add_assoc, ← BitVec.ofNat_add_ofNat]
    rw [bytesLength, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end Snappy.CompressBlock.ARM64
