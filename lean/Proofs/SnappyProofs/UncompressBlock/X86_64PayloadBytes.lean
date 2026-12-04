import SnappyProofs.UncompressBlock.X86_64Payload
import SnappyProofs.UncompressBlock.EthLib

namespace Snappy.UncompressBlock.X86_64

open X86
open EthLib.Networking.Snappy

def ByteView (memory : Mem) (base : Val) (bytes : ByteArray) : Prop :=
  ∀ index (valid : index < bytes.size),
    memory.read (base + BitVec.ofNat 64 index) = (bytes[index]'valid).toBitVec

def PayloadMove.sourceAddress (move : PayloadMove) (current : Cpu) : Val :=
  current.regs.get move.src

def PayloadMove.resultMem (move : PayloadMove) (current : Cpu) : Mem :=
  current.mem.writeSize move.size current.regs.r11 (current.mem.readSize move.size (move.sourceAddress current))

private theorem valid_width (move : PayloadMove) : move.size.bytes ≤ 8 := by cases move <;> decide

theorem PayloadMove.copied_lane (move : PayloadMove) (current : Cpu) (lane : Nat)
    (inside : lane < move.size.bytes) :
    (move.resultMem current).read (current.regs.r11 + BitVec.ofNat 64 lane) =
      current.mem.read (move.sourceAddress current + BitVec.ofNat 64 lane) :=
  read_copyN inside (valid_width move)

theorem PayloadMove.earlier_byte (move : PayloadMove) (current : Cpu) (address : Val)
    (outside : ¬ Region current.regs.r11 move.size.bytes address) :
    (move.resultMem current).read address = current.mem.read address :=
  read_writeN_outside _ _ _ _ _ outside

private theorem distinct_offsets (base : Val) {left right : Nat}
    (leftFits : left < 2 ^ 64) (rightFits : right < 2 ^ 64) (neq : left ≠ right) :
    base + BitVec.ofNat 64 left ≠ base + BitVec.ofNat 64 right := by
  intro equal
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp equal)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt leftFits, Nat.mod_eq_of_lt rightFits] at same
  exact neq same

/-- A machine transfer appends the loaded bytes to the already initialized
output, preserving all preceding bytes. -/
theorem PayloadMove.appends_bytes (move : PayloadMove) (current : Cpu) (base : Val)
    (written chunk : ByteArray)
    (prior : ByteView current.mem base written)
    (payload : ByteView current.mem (move.sourceAddress current) chunk)
    (width : chunk.size = move.size.bytes)
    (cursor : current.regs.r11 = base + BitVec.ofNat 64 written.size)
    (extent : written.size + chunk.size ≤ 2 ^ 64) :
    ByteView (move.resultMem current) base (written ++ chunk) := by
  intro index valid
  have full : index < written.size + chunk.size := by
    simpa only [ByteArray.size_append] using valid
  by_cases old : index < written.size
  · have outside : ¬ Region current.regs.r11 move.size.bytes (base + BitVec.ofNat 64 index) := by
      rintro ⟨lane, inside, equal⟩
      rw [cursor, BitVec.add_assoc, ← BitVec.ofNat_add] at equal
      rw [← width] at inside
      exact distinct_offsets base (by omega) (by omega) (by omega) equal
    rw [move.earlier_byte current _ outside, prior index old, ByteArray.getElem_append_left old]
  · let lane := index - written.size
    have chunkInside : lane < chunk.size := by dsimp [lane]; omega
    have readAddress : base + BitVec.ofNat 64 index =
        current.regs.r11 + BitVec.ofNat 64 lane := by
      rw [cursor, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      dsimp [lane]
      omega
    have transferLane : lane < move.size.bytes := width ▸ chunkInside
    rw [readAddress, move.copied_lane current lane transferLane, payload lane chunkInside,
      ByteArray.getElem_append_right (by omega)]
    try rfl

/-- A wide machine copy reads only the initialized prefix when its width
fits the offset. The byte-wise path also covers overlapping matches. -/
theorem PayloadMove.copy_matches_ethlib (move : PayloadMove) (current : Cpu) (base : Val)
    (written : ByteArray) (offset : Nat) (initialized : ByteView current.mem base written)
    (positive : 0 < offset) (offsetFits : offset ≤ written.size)
    (widthFits : move.size.bytes ≤ offset)
    (cursor : current.regs.r11 = base + BitVec.ofNat 64 written.size)
    (source : move.sourceAddress current = base + BitVec.ofNat 64 (written.size - offset))
    (extent : written.size + move.size.bytes ≤ 2 ^ 64) :
    ∃ decoded, copyBytes written offset move.size.bytes = .ok decoded ∧
      ByteView (move.resultMem current) base decoded := by
  let start := written.size - offset
  let chunk := written.extract start (start + move.size.bytes)
  have extentFits : start + move.size.bytes ≤ written.size := by
    change written.size - offset + move.size.bytes ≤ written.size
    omega
  have width : chunk.size = move.size.bytes := by
    simp only [chunk, ByteArray.size_extract, Nat.min_eq_left extentFits]
    omega
  have oldBytes : ByteView current.mem (move.sourceAddress current) chunk := by
    intro lane inside
    rw [source, BitVec.add_assoc, ← BitVec.ofNat_add]
    have bound : start + lane < written.size := by rw [width] at inside; dsimp [start]; omega
    rw [initialized (start + lane) bound]
    congr 1
    exact (ByteArray.getElem_extract (h := inside)).symm
  refine ⟨written ++ chunk, ?_, move.appends_bytes current base written chunk
    initialized oldBytes width cursor (by simpa only [width] using extent)⟩
  exact copyBytes_chunk written offset move.size.bytes positive offsetFits widthFits

end Snappy.UncompressBlock.X86_64
