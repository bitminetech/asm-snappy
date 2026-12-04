import SnappyProofs.Compress.ARM64Image
import SnappyProofs.CompressSize.Arithmetic
import SnappyReference.Block

namespace Snappy.Compress.ARM64

open Arm64 Snappy.CompressSize

def MaxBytes (count : Addr) : Addr := count + divSixShiftAdd count + 56

theorem maxBytes_nat (count : Addr) (bound : count.toNat < 2 ^ 32) :
    (MaxBytes count).toNat = SnappyReference.byteListHeaderSize + SnappyReference.blockBound count.toNat := by
  unfold MaxBytes SnappyReference.blockBound SnappyReference.byteListHeaderSize
  rw [divSixShiftAdd_correct count bound, BitVec.add_comm count (count / 6)]
  simpa only [Nat.add_assoc] using machine_size count bound

theorem high_mask (count : Addr) :
    (count &&& 0xffffffff00000000#64 == 0#64) = decide (count < 0x100000000#64) := by
  have split : count = count.extractLsb' 32 32 ++ count.extractLsb' 0 32 := by
    simpa using BitVec.eq_extractLsb'_append_extractLsb' count 32 (by decide)
  generalize count.extractLsb' 32 32 = high at split
  generalize count.extractLsb' 0 32 = low at split
  rw [split]
  change ((high ++ low) &&& (BitVec.allOnes 32 ++ 0#32) == 0#64) =
    decide ((high ++ low).toNat < 2 ^ 32)
  rw [BitVec.and_append, BitVec.and_allOnes, BitVec.and_zero]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq]
  rw [BitVec.toNat_append_eq_mul_add]
  have lowFits := low.isLt
  constructor
  · intro zero
    have hi : high = 0#32 := by
      have := congrArg (fun w : BitVec 64 => w.extractLsb' 32 32) zero
      change (high ++ 0#32).extractLsb' 32 32 = 0#32 at this
      exact (BitVec.extractLsb'_append_eq_left.symm.trans this)
    subst high
    simpa using lowFits
  · intro small
    have hi : high.toNat = 0 := by omega
    have eq : high = 0#32 := BitVec.eq_of_toNat_eq hi
    subst high
    rfl

theorem guard_high (count : Addr) :
    (count &&& 0xffffffff00000000#64 == 0#64) = decide (count.toNat < 2 ^ 32) := by
  exact high_mask count

theorem old_capacity_guard (count capacity : Nat) :
    (capacity < 24 ∨ capacity - 24 < 32 + count + count / 6) ↔
      capacity < 24 + SnappyReference.blockBound count := by
  unfold SnappyReference.blockBound
  omega

end Snappy.Compress.ARM64
