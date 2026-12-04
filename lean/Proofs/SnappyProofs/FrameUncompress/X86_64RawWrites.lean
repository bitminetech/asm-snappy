import SnappyProofs.FrameUncompress.X86_64RawBody
import SnappyProofs.FrameUncompress.X86_64Ownership

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)

theorem CopyWidth.writes (width : CopyWidth) (p : Placement) (src dst : Val) (count : Nat)
    (i : Nat) (within : i < width.size.bytes * count) :
    Written (width.loopEvents p src dst count) (dst + BitVec.ofNat 64 i) := by
  induction count generalizing src dst i with
  | zero =>
    rw [Nat.mul_zero] at within
    omega
  | succ count ih =>
    simp only [CopyWidth.loopEvents]
    by_cases first : i < width.size.bytes
    · apply Written.before
      let save := fetchEvent p.code (width.loadPC + 3) width.save.len ++ [⟨.write, dst, width.size.bytes⟩]
      refine ⟨save, ?_, ⟨.write, dst, width.size.bytes⟩, ?_, rfl, ⟨i, first, rfl⟩⟩
      · apply List.mem_append_left
        apply List.mem_append_right
        exact List.mem_cons_of_mem _ (List.mem_cons_self)
      · exact List.mem_append_right _ List.mem_cons_self
    · have rest : i - width.size.bytes < width.size.bytes * count := by
        rw [Nat.mul_succ] at within
        omega
      have covered := ih (src + width.stepAmount) (dst + width.stepAmount) (i - width.size.bytes) rest
      have normalized : dst + width.stepAmount + BitVec.ofNat 64 (i - width.size.bytes) =
          dst + BitVec.ofNat 64 i := by
        rw [CopyWidth.stepAmount, BitVec.add_assoc, ← BitVec.ofNat_add,
          show width.size.bytes + (i - width.size.bytes) = i by omega]
      rw [normalized] at covered
      exact Written.after covered

theorem rawCopyWritten (p : Placement) (src dst : Val) (count i : Nat) (fits : i < count) :
    Written (rawCopyEvents p src dst count) (dst + BitVec.ofNat 64 i) := by
  unfold rawCopyEvents
  by_cases early : i < 8 * (count / 8)
  · exact Written.before (CopyWidth.word.writes p src dst (count / 8) i early)
  · have late : i - 8 * (count / 8) < CopyWidth.byte.size.bytes * (count % 8) := by
      change i - 8 * (count / 8) < 1 * (count % 8)
      omega
    have covered := CopyWidth.byte.writes p (src + BitVec.ofNat 64 (8 * (count / 8)))
      (dst + BitVec.ofNat 64 (8 * (count / 8))) (count % 8) _ late
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (count / 8) + (i - 8 * (count / 8)) = i by omega] at covered
    exact Written.after covered

theorem rawBodyWritten (p : Placement) {offset width produced i : Nat} (fits : i < width) :
    Written (rawBodyEvents p offset width produced) (rawDest p produced + BitVec.ofNat 64 i) :=
  (rawCopyWritten p (p.data + BitVec.ofNat 64 offset) (rawDest p produced) width i fits).after.before

end Snappy.FrameUncompress.X86_64
