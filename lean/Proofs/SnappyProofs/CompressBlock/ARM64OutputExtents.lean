import SnappyProofs.CompressBlock.ARM64LayoutSpec
import SnappyProofs.CompressBlock.ARM64CopyWrite
import SnappyProofs.CompressBlock.ARM64SpanFrame

namespace Snappy.CompressBlock.ARM64

open Arm64
open SnappyProofs.ARM64Memory

theorem OutputExtent.shift {base dst : Addr} {m : Memory} {capacity offset : Nat}
    (extent : OutputExtent base m dst capacity) (within : offset ≤ capacity) :
    OutputExtent base m (dst + BitVec.ofNat 64 offset) (capacity - offset) := by
  constructor
  · intro atByte width fit
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact extent.writable _ _ (by omega)
  · intro atByte fit
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact extent.outside _ (by omega)

theorem OutputExtent.byte {base dst : Addr} {m : Memory} {capacity : Nat}
    (extent : OutputExtent base m dst capacity) (positive : 0 < capacity) :
    m.canWrite dst 1 = true := by
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using extent.writable 0 1 (by omega)

theorem OutputExtent.byteOutside {base dst : Addr} {m : Memory} {capacity : Nat}
    (extent : OutputExtent base m dst capacity) (positive : 0 < capacity) : OutsideCode base dst := by
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using extent.outside 0 positive

private theorem copy_grant {base dst : Addr} {m : Memory} {capacity : Nat}
    (extent : OutputExtent base m dst capacity) (fits : 3 ≤ capacity) :
    FragmentGrant base m dst :=
  ⟨extent.byte (by omega), extent.writable 1 2 (by omega),
    extent.byteOutside (by omega), extent.outside 1 (by omega), extent.outside 2 (by omega)⟩

private theorem final_grant {base dst offset length : Addr} {m : Memory} {capacity : Nat}
    (extent : OutputExtent base m dst capacity) (fits : 3 ≤ capacity) :
    FinalCopyAccess base m dst offset length := by
  refine ⟨extent.byte (by omega), ?_, extent.byteOutside (by omega), extent.outside 1 (by omega)⟩
  split <;> exact extent.writable 1 _ (by omega)

private theorem fixed_copy_extent {base dst offset : Addr} {m : Memory} {capacity : Nat} {tag : BitVec 8}
    (extent : OutputExtent base m dst capacity) (fits : 3 ≤ capacity) :
    OutputExtent base (fixedCopyMemory m dst offset tag) (dst + 3) (capacity - 3) := by
  have same (addr : Addr) (width : Nat) :
      (fixedCopyMemory m dst offset tag).canWrite addr width = m.canWrite addr width := by
    apply allPerm_eq
    intro atByte
    simp only [fixedCopyMemory, Memory.write16, write8_perm]
  have next := extent.shift (offset := 3) fits
  exact ⟨fun offset width atByte => (same _ _).trans (next.writable offset width atByte), next.outside⟩

/-- An output suffix at least as long as the source match grants
all linked copy stores and the final tag. -/
theorem OutputExtent.copyAccess {base dst offset : Addr} {m : Memory} {capacity length : Nat}
    (extent : OutputExtent base m dst capacity) (image : HasImage base m)
    (minLength : 4 ≤ length) (fits : length ≤ capacity) :
    FragmentAccess base m dst offset length ∧
      let fragments := fragmentSchedule m dst offset length
      FinalCopyAccess base fragments.memory fragments.cursor offset (BitVec.ofNat 64 fragments.remaining) := by
  induction length using Nat.strongRecOn generalizing m dst capacity with
  | _ n ih =>
    rw [FragmentAccess]
    by_cases full : 68 ≤ n
    · have g := copy_grant extent (by omega)
      have e : OutputExtent base (fixedCopyMemory m dst offset 254) (dst + 3) (capacity - 3) :=
        fixed_copy_extent extent (by omega)
      have ⟨rest, final⟩ := ih (n - 64) (by omega) e (fixed_copy_image image g) (by omega) (by omega)
      rw [dite_eq_left full, fragmentSchedule, dite_eq_left full]
      exact ⟨⟨image, g, rest⟩, final⟩
    · rw [dite_eq_right full, fragmentSchedule, dite_eq_right full]
      by_cases spare : 64 < n
      · rw [ite_eq_left spare, ite_eq_left spare]
        have e : OutputExtent base (fixedCopyMemory m dst offset 238) (dst + 3) (capacity - 3) :=
          fixed_copy_extent extent (by omega)
        exact ⟨⟨image, copy_grant extent (by omega)⟩, final_grant e (by omega)⟩
      · rw [ite_eq_right spare, ite_eq_right spare]
        exact ⟨⟨image, trivial⟩, final_grant extent (by omega)⟩

/-- Once the current prefix is written, the disjoint suffix keeps
its original write grants for the next encoder operation. -/
theorem OutputExtent.afterSpan {base dst : Addr} {m n : Memory} {capacity : Nat} {bytes : List UInt8}
    (extent : OutputExtent base m dst capacity) (written : WriteSpan m n dst bytes)
    (inside : bytes.length ≤ capacity) (capacityFits : capacity ≤ 2 ^ 64) :
    OutputExtent base n (dst + BitVec.ofNat 64 bytes.length) (capacity - bytes.length) := by
  have tail := extent.shift inside
  refine ⟨?_, tail.outside⟩
  intro off width fits
  have same : CellsAgree n m (dst + BitVec.ofNat 64 bytes.length + BitVec.ofNat 64 off) width := by
    apply written.agree
    intro i hi j hj eq
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.add_assoc, BitVec.ofNat_add_ofNat] at eq
    have h := congrArg BitVec.toNat ((BitVec.add_right_inj dst).mp eq)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bytes.length + (off + i) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at h
    omega
  exact same.canWrite.trans (tail.writable off width fits)

end Snappy.CompressBlock.ARM64
