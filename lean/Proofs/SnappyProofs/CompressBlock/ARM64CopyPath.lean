import SnappyProofs.CompressBlock.ARM64CopyEncoding
import SnappyProofs.CompressBlock.Bound

namespace Snappy.CompressBlock.ARM64

open Arm64 EthLib.Networking.Snappy
open EthLib.Networking.Proofs.Snappy.Encode

def referenceCopies (offset length : Nat) : List UInt8 :=
  (emitCopies offset ByteArray.empty length).toList

theorem referenceCopies_bounded (offset length : Nat) (minimum : 4 ≤ length) :
    (referenceCopies offset length).length + 1 ≤ length := by
  unfold referenceCopies
  rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]
  simpa only [ByteArray.size_empty, Nat.zero_add] using copies_save_byte offset length ByteArray.empty minimum

private theorem ref_split (offset length n : Nat) (positive : length ≠ 0)
    (split : (if maxCopyLength + 4 ≤ length then maxCopyLength
      else if maxCopyLength < length then maxCopyLength - 4 else length) = n) :
    referenceCopies offset length = copyElement offset n ++ referenceCopies offset (length - n) := by
  rw [referenceCopies, referenceCopies, EthLib.Base.toList_eq_data_toList, EthLib.Base.toList_eq_data_toList]
  conv => lhs; rw [emitCopies, ite_eq_right positive, split, toList_emitCopies]
  simp

private theorem final_ref (offset length : Nat) (minimum : 4 ≤ length) (maximum : length ≤ 64) :
    referenceCopies offset length = copyElement offset length := by
  rw [ref_split offset length length (by omega) (by simp [maxCopyLength, show ¬68 ≤ length by omega,
    show ¬64 < length by omega]), Nat.sub_self]
  have empty : referenceCopies offset 0 = [] := by simp [referenceCopies, emitCopies]
  rw [empty, List.append_nil]

/-- Memory and cursor after the complete copy split and final tag. -/
def scheduledCopyMemory (m : Memory) (dst offset : Addr) (length : Nat) : Memory :=
  let fragments := fragmentSchedule m dst offset length
  finalCopyMemory fragments.memory fragments.cursor offset (BitVec.ofNat 64 fragments.remaining)

def scheduledCopyCursor (m : Memory) (dst offset : Addr) (length : Nat) : Addr :=
  let fragments := fragmentSchedule m dst offset length
  finalCopyCursor fragments.cursor offset (BitVec.ofNat 64 fragments.remaining)

/-- The entire hardware copy schedule produces the exact bytes of
the pinned EthLib copy encoder. -/
theorem scheduled_copy_encoding (m : Memory) (dst offset : Addr) (length : Nat)
    (minimum : 4 ≤ length) (fits : length ≤ 65536) :
    WriteSpan m (scheduledCopyMemory m dst offset length) dst (referenceCopies offset.toNat length) ∧
      scheduledCopyCursor m dst offset length = dst + BitVec.ofNat 64 (referenceCopies offset.toNat length).length := by
  induction length using Nat.strongRecOn generalizing m dst with
  | _ n ih =>
    by_cases full : 68 ≤ n
    · have pieces := ref_split offset.toNat n 64 (by omega) (by simp [maxCopyLength, full])
      have notSmall : ¬(4 ≤ 64 ∧ 64 ≤ 11 ∧ offset.toNat < copyOneOffsetBound) := by omega
      rw [copyElement, ite_eq_right notSmall] at pieces
      have fixed := fixed_copy_encoding m dst offset 64 254 (by decide +kernel)
      have ⟨tail, cursor⟩ := ih (n - 64) (by omega) (fixedCopyMemory m dst offset 254) (dst + 3)
        (by omega) (by omega)
      have room : (copyTwo offset.toNat 64).length + (referenceCopies offset.toNat (n - 64)).length ≤ 2 ^ 64 := by
        rw [← List.length_append, ← pieces]
        have b := referenceCopies_bounded offset.toNat n minimum
        omega
      have body := fixed.append tail room
      constructor
      · unfold scheduledCopyMemory
        rw [fragmentSchedule, dite_eq_left full, pieces]
        exact body
      · unfold scheduledCopyCursor at cursor ⊢
        rw [fragmentSchedule, dite_eq_left full, cursor, pieces, List.length_append,
          ← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc]
        rfl
    · by_cases spare : 64 < n
      · have pieces := ref_split offset.toNat n 60 (by omega) (by simp [maxCopyLength, full, spare])
        have notSmall : ¬(4 ≤ 60 ∧ 60 ≤ 11 ∧ offset.toNat < copyOneOffsetBound) := by omega
        rw [copyElement, ite_eq_right notSmall] at pieces
        rw [final_ref offset.toNat (n - 60) (by omega) (by omega)] at pieces
        have fixed := fixed_copy_encoding m dst offset 60 238 (by decide +kernel)
        have valid : (BitVec.ofNat 64 (n - 60)).toNat = n - 60 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have ⟨tail, cursor⟩ := final_copy_encoding (fixedCopyMemory m dst offset 238) (dst + 3)
          offset (BitVec.ofNat 64 (n - 60)) (by rw [valid]; omega) (by rw [valid]; omega)
        rw [valid] at tail cursor
        have room : (copyTwo offset.toNat 60).length + (copyElement offset.toNat (n - 60)).length ≤ 2 ^ 64 := by
          rw [← List.length_append, ← pieces]
          have b := referenceCopies_bounded offset.toNat n minimum
          omega
        have body := fixed.append tail room
        constructor
        · unfold scheduledCopyMemory
          rw [fragmentSchedule, dite_eq_right full, ite_eq_left spare, pieces]
          exact body
        · unfold scheduledCopyCursor
          rw [fragmentSchedule, dite_eq_right full, ite_eq_left spare]
          change finalCopyCursor (dst + 3) offset (BitVec.ofNat 64 (n - 60)) = _
          rw [cursor, pieces, List.length_append, ← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc]
          rfl
      · have valid : (BitVec.ofNat 64 n).toNat = n := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have ⟨body, cursor⟩ := final_copy_encoding m dst offset (BitVec.ofNat 64 n)
          (by rwa [valid]) (by rw [valid]; omega)
        rw [valid] at body cursor
        rw [final_ref offset.toNat n minimum (by omega)]
        constructor
        · unfold scheduledCopyMemory
          rw [fragmentSchedule, dite_eq_right full, ite_eq_right spare]
          exact body
        · unfold scheduledCopyCursor
          rw [fragmentSchedule, dite_eq_right full, ite_eq_right spare]
          exact cursor

end Snappy.CompressBlock.ARM64
