import SnappyProofs.FrameCompress.RISCV64Invocation

noncomputable section

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64

def linkedCapacity (n : Addr) : Addr := ((((65535#64 + n) >>> 16) <<< 3) + n) + 10#64

theorem capacity_natural {n : Nat} (bounded : n < 2 ^ 56) :
    24 + SnappyReference.frameBound n < 2 ^ 64 := by
  change 24 + (10 + n + 8 * ((n + 65536 - 1) / 65536)) < 2 ^ 64
  omega

theorem linkedCapacity_exact {n : Nat} (bounded : n < 2 ^ 56) :
    (linkedCapacity (BitVec.ofNat 64 n)).toNat = SnappyReference.frameBound n := by
  have round : (65535#64 + BitVec.ofNat 64 n).toNat = n + 65535 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
    change (65535 + n) % 2 ^ 64 = _
    omega
  have overhead : (((65535#64 + BitVec.ofNat 64 n) >>> 16) <<< 3).toNat = 8 * ((n + 65535) / 65536) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, round, Nat.shiftLeft_eq]
    change (((n + 65535) / 65536) * 8) % 2 ^ 64 = _
    omega
  rw [linkedCapacity, BitVec.toNat_add, BitVec.toNat_add, overhead, BitVec.toNat_ofNat]
  change (((8 * ((n + 65535) / 65536) + n % 2 ^ 64) % 2 ^ 64) + 10) % 2 ^ 64 =
    10 + n + 8 * ((n + 65536 - 1) / 65536)
  omega

theorem native_capacity {start : Invocation} {image : Encoder.Image} (entry : Entry image start) :
    requiredCapacity start.place < 2 ^ 64 ∧
    (linkedCapacity (BitVec.ofNat 64 start.place.bytes.length)).toNat =
      SnappyReference.frameBound start.place.bytes.length :=
  ⟨capacity_natural entry.source_length, linkedCapacity_exact entry.source_length⟩

end Snappy.FrameCompress.RISCV64
