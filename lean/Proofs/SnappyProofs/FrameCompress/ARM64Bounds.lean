import SnappyProofs.FrameCompress.ARM64Image
import SnappyReference.Frame

namespace Snappy.FrameCompress.ARM64

open EthLib.Networking.Snappy

def scratchBytes : Nat := 109272

def tableBytes : Nat := 32768

def blockOffset : Nat := 8 + tableBytes

def limitWord (count : Addr) : Addr :=
  count + (((count + 65535#64) >>> 16) <<< 3) + 10#64

/-- The loader's ordinary user-address extent is much smaller than the
64-bit word range, so the linked capacity check computes the exact bound. -/
theorem frame_bound_fits {count : Nat} (mapped : count < 2 ^ 56) :
    SnappyReference.frameBound count < 2 ^ 64 := by
  change 10 + count + 8 * ((count + 65536 - 1) / 65536) < 2 ^ 64
  omega

theorem limitWord_eq {count : Nat} (mapped : count < 2 ^ 56) :
    limitWord (BitVec.ofNat 64 count) = BitVec.ofNat 64 (SnappyReference.frameBound count) := by
  have countWord : (BitVec.ofNat 64 count).toNat = count :=
    Nat.mod_eq_of_lt (by omega)
  have rounded : (BitVec.ofNat 64 count + 65535#64).toNat = count + 65535 := by
    rw [BitVec.toNat_add, countWord]
    change (count + 65535) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have chunks : ((BitVec.ofNat 64 count + 65535#64) >>> 16).toNat =
      (count + 65535) / 65536 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, rounded]
  have overhead : (((BitVec.ofNat 64 count + 65535#64) >>> 16) <<< 3).toNat =
      (count + 65535) / 65536 * 8 := by
    rw [BitVec.toNat_shiftLeft, chunks, Nat.shiftLeft_eq]
    change ((count + 65535) / 65536 * 8) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  unfold limitWord
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, countWord, overhead]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (frame_bound_fits mapped)]
  change ((count + (count + 65535) / 65536 * 8) % 2 ^ 64 + 10) % 2 ^ 64 =
    10 + count + 8 * ((count + 65536 - 1) / 65536)
  rw [Nat.mod_eq_of_lt (by omega : count + (count + 65535) / 65536 * 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem next_chunk {total position : Nat} (more : position < total) :
    0 < min (total - position) maxChunkLength ∧ min (total - position) maxChunkLength ≤ maxChunkLength ∧
      position + min (total - position) maxChunkLength ≤ total := by
  change 0 < min (total - position) 65536 ∧ min (total - position) 65536 ≤ 65536 ∧
    position + min (total - position) 65536 ≤ total
  omega

theorem frame_bound_step {count : Nat} (remaining : 0 < count) :
    SnappyReference.frameBound count =
      SnappyReference.frameBound (count - min count maxChunkLength) + min count maxChunkLength + 8 := by
  change 10 + count + 8 * ((count + 65536 - 1) / 65536) =
    (10 + (count - min count 65536) + 8 * (((count - min count 65536) + 65536 - 1) / 65536)) +
      min count 65536 + 8
  by_cases small : count ≤ 65536
  · rw [Nat.min_eq_left small]
    omega
  · rw [Nat.min_eq_right (by omega : 65536 ≤ count)]
    omega

theorem scratch_fits {count : Nat} (maximum : count ≤ maxChunkLength) :
    blockOffset + 3 + SnappyReference.blockBound count ≤ scratchBytes := by
  change count ≤ 65536 at maximum
  simp only [blockOffset, tableBytes, scratchBytes, SnappyReference.blockBound]
  omega

end Snappy.FrameCompress.ARM64
