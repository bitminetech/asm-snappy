import SnappyProofs.UncompressBlock.ARM64Cursors
import SnappyProofs.UncompressBlock.EthLib

namespace Snappy.UncompressBlock.ARM64

open Arm64
open EthLib.Networking.Snappy

@[local simp]
private theorem byte_read_write_same (memory : Memory) (address : Address) (byte : BitVec 8) :
    (memory.write8 address byte).read8 address = byte := by
  simp [Memory.read8, Memory.write8]

@[local simp]
private theorem byte_read_write_other (memory : Memory) (base address : Address) (byte : BitVec 8)
    (outside : address ≠ base) :
    (memory.write8 base byte).read8 address = memory.read8 address := by
  simp [Memory.read8, Memory.write8, outside]

private theorem doubleword_copy_lane (memory : Memory) (source target : Address) (lane : Nat)
    (inside : lane < 8) :
    (memory.write64 target (memory.read64 source)).read8 (target + BitVec.ofNat 64 lane) =
      memory.read8 (source + BitVec.ofNat 64 lane) := by
  have lanes : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 ∨
      lane = 4 ∨ lane = 5 ∨ lane = 6 ∨ lane = 7 := by omega
  rcases lanes with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Memory.write64, Memory.read64, BitVec.add_right_inj]
  all_goals
    repeat' first
    | exact BitVec.extractLsb'_append_eq_right
    | rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
    | simp

/-- The actual machine transfer writes each source byte to its corresponding
lane, with the little-endian load and store canceling on the eight-byte path. -/
theorem Transfer.copied_lane (transfer : Transfer) (initial : State) (lane : Nat)
    (inside : lane < transfer.size.bytes) :
    (transfer.after initial).mem.read8 (outputCursor initial + BitVec.ofNat 64 lane) =
      initial.mem.read8 (transfer.sourceAddress initial + BitVec.ofNat 64 lane) := by
  rcases transfer with ⟨literal, wide⟩
  cases wide
  · change lane < 1 at inside
    obtain rfl : lane = 0 := by omega
    simp [Transfer.after, Transfer.value, Transfer.size, Memory.writeSized, Memory.readSized]
  · exact doubleword_copy_lane initial.mem _ _ lane inside

theorem Transfer.earlier_byte (transfer : Transfer) (current : State) (address : Address)
    (outside : ∀ lane < transfer.size.bytes,
      address ≠ outputCursor current + BitVec.ofNat 64 lane) :
    (transfer.after current).mem.read8 address = current.mem.read8 address := by
  rcases transfer with ⟨literal, wide⟩
  cases wide
  · have h0 : address ≠ outputCursor current := by
      simpa using outside 0 (by change 0 < 1; decide)
    simp [Transfer.after, Transfer.size, Memory.writeSized, h0]
  · have h0 : address ≠ outputCursor current := by
      simpa using outside 0 (by change 0 < 8; decide)
    have h1 : address ≠ outputCursor current + 1#64 := outside 1 (by change 1 < 8; decide)
    have h2 : address ≠ outputCursor current + 2#64 := outside 2 (by change 2 < 8; decide)
    have h3 : address ≠ outputCursor current + 3#64 := outside 3 (by change 3 < 8; decide)
    have h4 : address ≠ outputCursor current + 4#64 := outside 4 (by change 4 < 8; decide)
    have h5 : address ≠ outputCursor current + 5#64 := outside 5 (by change 5 < 8; decide)
    have h6 : address ≠ outputCursor current + 6#64 := outside 6 (by change 6 < 8; decide)
    have h7 : address ≠ outputCursor current + 7#64 := outside 7 (by change 7 < 8; decide)
    simp [Transfer.after, Transfer.size, Memory.writeSized, Memory.write64,
      h0, h1, h2, h3, h4, h5, h6, h7]


def ByteView (memory : Memory) (base : Address) (bytes : ByteArray) : Prop :=
  ∀ index (valid : index < bytes.size),
    memory.read8 (base + BitVec.ofNat 64 index) = (bytes[index]'valid).toBitVec

private theorem distinct_offsets (base : Address) {left right : Nat}
    (leftFits : left < 2 ^ 64) (rightFits : right < 2 ^ 64) (neq : left ≠ right) :
    base + BitVec.ofNat 64 left ≠ base + BitVec.ofNat 64 right := by
  intro equal
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp equal)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt leftFits, Nat.mod_eq_of_lt rightFits] at same
  exact neq same

/-- A guarded machine transfer appends the loaded bytes to the already
initialized output, preserving all bytes that preceded the transfer. -/
theorem Transfer.appends_bytes (transfer : Transfer) (current : State) (base : Address)
    (written chunk : ByteArray)
    (prior : ByteView current.mem base written)
    (payload : ByteView current.mem (transfer.sourceAddress current) chunk)
    (width : chunk.size = transfer.size.bytes)
    (cursor : outputCursor current = base + BitVec.ofNat 64 written.size)
    (extent : written.size + chunk.size ≤ 2 ^ 64) :
    ByteView (transfer.after current).mem base (written ++ chunk) := by
  intro index valid
  have full : index < written.size + chunk.size := by
    simpa only [ByteArray.size_append] using valid
  by_cases old : index < written.size
  · have outside (lane : Nat) (inside : lane < transfer.size.bytes) :
        base + BitVec.ofNat 64 index ≠ outputCursor current + BitVec.ofNat 64 lane := by
      rw [cursor, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [← width] at inside
      exact distinct_offsets base (by omega) (by omega) (by omega)
    rw [transfer.earlier_byte current _ outside, prior index old, ByteArray.getElem_append_left old]
  · let lane := index - written.size
    have chunkInside : lane < chunk.size := by dsimp [lane]; omega
    have readAddress : base + BitVec.ofNat 64 index =
        outputCursor current + BitVec.ofNat 64 lane := by
      rw [cursor, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      dsimp [lane]
      omega
    have transferLane : lane < transfer.size.bytes := width ▸ chunkInside
    rw [readAddress, transfer.copied_lane current lane transferLane, payload lane chunkInside,
      ByteArray.getElem_append_right (by omega)]
    try rfl

/-- Connect a single machine copy iteration to the actual EthLib copy
decoder. A wider machine transfer is justified by the offset bound. -/
theorem Transfer.copy_matches_ethlib (transfer : Transfer) (current : State) (base : Address)
    (written : ByteArray) (offset : Nat) (initialized : ByteView current.mem base written)
    (positive : 0 < offset) (offsetFits : offset ≤ written.size)
    (widthFits : transfer.size.bytes ≤ offset)
    (cursor : outputCursor current = base + BitVec.ofNat 64 written.size)
    (source : transfer.sourceAddress current = base + BitVec.ofNat 64 (written.size - offset))
    (extent : written.size + transfer.size.bytes ≤ 2 ^ 64) :
    ∃ decoded, copyBytes written offset transfer.size.bytes = .ok decoded ∧
      ByteView (transfer.after current).mem base decoded := by
  let start := written.size - offset
  let chunk := written.extract start (start + transfer.size.bytes)
  have extentFits : start + transfer.size.bytes ≤ written.size := by
    change written.size - offset + transfer.size.bytes ≤ written.size
    omega
  have width : chunk.size = transfer.size.bytes := by
    simp only [chunk, ByteArray.size_extract, Nat.min_eq_left extentFits]
    omega
  have oldBytes : ByteView current.mem (transfer.sourceAddress current) chunk := by
    intro lane inside
    rw [source, BitVec.add_assoc, ← BitVec.ofNat_add]
    have bound : start + lane < written.size := by rw [width] at inside; dsimp [start]; omega
    rw [initialized (start + lane) bound]
    congr 1
    exact (ByteArray.getElem_extract (h := inside)).symm
  refine ⟨written ++ chunk, ?_, transfer.appends_bytes current base written chunk
    initialized oldBytes width cursor (by simpa only [width] using extent)⟩
  exact copyBytes_chunk written offset transfer.size.bytes positive offsetFits widthFits

end Snappy.UncompressBlock.ARM64
