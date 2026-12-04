import SnappyProofs.FrameUncompress.RISCV64LocalRows
import EthLib.Base.Proofs.ByteOrder

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.ReadLength.RISCV64 (Region containsOffset separatedPoint)
open EthLib.Base.ByteOrder

theorem sourceByte {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (n : Nat) (inside : n < start.place.bytes.size) :
    cursor.memory.read8 (start.place.data + BitVec.ofNat 64 n) = (start.place.bytes[n]'inside).toBitVec := by
  have region : start.place.encoded ∈ start.place.borrowed := by simp [Placement.borrowed]
  have mapped := entry.mapped _ (List.mem_append_left _ (List.mem_append_right _ region))
  have lane := containsOffset mapped (offset := n) (width := 1)
    (by change n + 1 ≤ start.place.bytes.size; omega) (by decide)
  have outside : ¬Within start.place.mutable (start.place.data + BitVec.ofNat 64 n) 1 := by
    rintro ⟨owned, present, overlaps⟩
    exact separatedPoint (entry.writeSeparate owned present start.place.encoded (List.mem_append_right _ region)) overlaps lane
  unfold Arm64.Memory.read8
  rw [cursor.cells _ outside]
  exact entry.source n inside

def laneWord (b : UInt8) : Addr := b.toBitVec.zeroExtend 64

theorem laneWordNat (b : UInt8) : (laneWord b).toNat = b.toNat :=
  BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)

def widthWord (low middle high : UInt8) : Addr :=
  (laneWord low ||| (laneWord middle <<< 8)) ||| (laneWord high <<< 16)

set_option maxRecDepth 15000 in
theorem decodedWidth (low middle high : UInt8) : (widthWord low middle high).toNat = ofLE #v[low, middle, high] := by
  have smallL : low.toNat < 2 ^ 8 := low.toBitVec.isLt
  have smallM : middle.toNat < 2 ^ 8 := middle.toBitVec.isLt
  have smallH : high.toNat < 2 ^ 8 := high.toBitVec.isLt
  have first : low.toNat ||| middle.toNat * 2 ^ 8 = middle.toNat * 2 ^ 8 + low.toNat := by
    rw [Nat.or_comm, Nat.mul_comm middle.toNat]
    exact (Nat.two_pow_add_eq_or_of_lt smallL middle.toNat).symm
  have tailFits : middle.toNat * 2 ^ 8 + low.toNat < 2 ^ 16 := by omega
  have second : middle.toNat * 2 ^ 8 + low.toNat ||| high.toNat * 2 ^ 16 =
      high.toNat * 2 ^ 16 + (middle.toNat * 2 ^ 8 + low.toNat) := by
    rw [Nat.or_comm, Nat.mul_comm high.toNat]
    exact (Nat.two_pow_add_eq_or_of_lt tailFits high.toNat).symm
  unfold widthWord
  rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft]
  simp only [laneWordNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : middle.toNat * 2 ^ 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : high.toNat * 2 ^ 16 < 2 ^ 64), first, second, ofLE_eq_foldr]
  change high.toNat * 65536 + (middle.toNat * 256 + low.toNat) =
    low.toNat + 256 * (middle.toNat + 256 * high.toNat)
  omega

end Snappy.FrameUncompress.RISCV64
