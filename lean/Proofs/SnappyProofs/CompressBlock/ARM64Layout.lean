import SnappyProofs.CompressBlock.ARM64Permissions
import SnappyProofs.CompressBlock.ARM64PayloadFrame

namespace Snappy.CompressBlock.ARM64

open Arm64
open SnappyProofs.ARM64Memory

private theorem addr_succ (addr : Addr) (stride i : Nat) :
    addr + BitVec.ofNat 64 stride + BitVec.ofNat 64 (stride * i) =
      addr + BitVec.ofNat 64 (stride * (i + 1)) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  rw [Nat.mul_succ, Nat.add_comm (stride * i) stride]

/-- The word loop's permission schedule follows from its fixed initial
word accesses and disjoint output/code ranges. -/
theorem word_access_of_layout {base src dst : Addr} {m : Memory} {n : Nat}
    (image : HasImage base m)
    (readable : ∀ i < n, m.canRead (src + BitVec.ofNat 64 (8 * i)) 8 = true)
    (writable : ∀ i < n, m.canWrite (dst + BitVec.ofNat 64 (8 * i)) 8 = true)
    (outside : ∀ i < n, ∀ k < 8, OutsideCode base (dst + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k)) :
    WordAccess base m src dst n := by
  induction n generalizing m src dst with
  | zero => exact image
  | succ n ih =>
    have rd := readable 0 (by omega)
    have wr := writable 0 (by omega)
    have keep : HasImage base (m.write64 dst (m.read64 src)) :=
      write_word_preserves_image image (fun k hk => by simpa only [Nat.mul_zero,
        BitVec.ofNat_eq_ofNat, BitVec.add_zero] using outside 0 (by omega) k hk)
    refine ⟨image, ?_, ?_, ih keep ?_ ?_ ?_⟩
    · simpa only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using rd
    · simpa only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using wr
    · intro i hi
      rw [show src + 8 + BitVec.ofNat 64 (8 * i) =
          src + BitVec.ofNat 64 (8 * (i + 1)) from addr_succ src 8 i]
      exact write64_keeps_readable m dst (m.read64 src) _ _ (readable (i + 1) (by omega))
    · intro i hi
      rw [show dst + 8 + BitVec.ofNat 64 (8 * i) =
          dst + BitVec.ofNat 64 (8 * (i + 1)) from addr_succ dst 8 i]
      exact (write64_canWrite m dst (m.read64 src) _ _).trans (writable (i + 1) (by omega))
    · intro i hi k hk
      rw [show dst + 8 + BitVec.ofNat 64 (8 * i) =
          dst + BitVec.ofNat 64 (8 * (i + 1)) from addr_succ dst 8 i]
      exact outside (i + 1) (by omega) k hk

/-- The residual byte loop derives its permission schedule from the
initial extents, preserving both unread input bytes and loaded code. -/
theorem tail_access_of_layout {base src dst : Addr} {m : Memory} {n : Nat}
    (image : HasImage base m)
    (readable : ∀ i < n, m.canRead (src + BitVec.ofNat 64 i) 1 = true)
    (writable : ∀ i < n, m.canWrite (dst + BitVec.ofNat 64 i) 1 = true)
    (disjoint : ∀ i < n, ∀ j < n, src + BitVec.ofNat 64 i ≠ dst + BitVec.ofNat 64 j)
    (outside : ∀ i < n, OutsideCode base (dst + BitVec.ofNat 64 i)) :
    TailAccess base m src dst n := by
  induction n generalizing m src dst with
  | zero => exact image
  | succ n ih =>
    have rd := readable 0 (by omega)
    have wr := writable 0 (by omega)
    have keep : HasImage base (m.write8 dst (m.read8 src)) :=
      write_byte_preserves_image image (by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using (outside 0 (by omega)))
    have next (a : Addr) (i : Nat) : a + 1 + BitVec.ofNat 64 i =
        a + BitVec.ofNat 64 (i + 1) := by
      change a + BitVec.ofNat 64 1 + BitVec.ofNat 64 i = _
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_comm 1 i]
    refine ⟨image, ?_, ?_, ih keep ?_ ?_ ?_ ?_⟩
    · simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using rd
    · simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using wr
    · intro i hi
      rw [next]
      have distinct := disjoint (i + 1) (by omega) 0 (by omega)
      rw [write_byte_readable _ _ _ _ (by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using distinct)]
      exact readable (i + 1) (by omega)
    · intro i hi
      rw [next, write_byte_writable]
      exact writable (i + 1) (by omega)
    · intro i hi j hj
      rw [next, next]
      exact disjoint (i + 1) (by omega) (j + 1) (by omega)
    · intro i hi
      rw [next]
      exact outside (i + 1) (by omega)


private theorem words_image {base src dst : Addr} {m : Memory} {n : Nat}
    (access : WordAccess base m src dst n) : HasImage base (literalWordsMemory m src dst n) := by
  induction n generalizing m src dst with
  | zero => exact access
  | succ n ih => exact ih access.2.2.2

private theorem words_readable (m : Memory) (src dst readAt : Addr) (n size : Nat)
    (readable : m.canRead readAt size = true) :
    (literalWordsMemory m src dst n).canRead readAt size = true := by
  induction n generalizing m src dst with
  | zero => exact readable
  | succ n ih => exact ih _ _ _ (write64_keeps_readable m dst (m.read64 src) _ _ readable)

/-- Initial contiguous extents for the literal payload. The source and
destination do not overlap, and writes cannot change instruction fetches. -/
structure LiteralLayout (base : Addr) (mem : Memory) (src dst : Addr) (count : Nat) : Prop where
  image : HasImage base mem
  readable : ∀ offset width, offset + width ≤ count →
    mem.canRead (src + BitVec.ofNat 64 offset) width = true
  writable : ∀ offset width, offset + width ≤ count →
    mem.canWrite (dst + BitVec.ofNat 64 offset) width = true
  disjoint : ∀ i < count, ∀ j < count, src + BitVec.ofNat 64 i ≠ dst + BitVec.ofNat 64 j
  outside : ∀ i < count, OutsideCode base (dst + BitVec.ofNat 64 i)

theorem LiteralLayout.grant {base src dst : Addr} {m : Memory} {count : Nat}
    (layout : LiteralLayout base m src dst count) : LiteralPayloadAccess base m src dst count := by
  let words := count / 8
  let tail := count % 8
  have countEq : count = 8 * words + tail := (Nat.div_add_mod count 8).symm
  have wordGrant : WordAccess base m src dst words := by
    refine word_access_of_layout layout.image (fun i bound => layout.readable (8 * i) 8 (by omega))
      (fun i bound => layout.writable (8 * i) 8 (by omega)) ?_
    intro i bound k fits
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact layout.outside (8 * i + k) (by omega)
  let mid := literalWordsMemory m src dst words
  let nextSrc := src + BitVec.ofNat 64 (8 * words)
  let nextDst := dst + BitVec.ofNat 64 (8 * words)
  have address (p : Addr) (i : Nat) :
      (p + BitVec.ofNat 64 (8 * words)) + BitVec.ofNat 64 i =
        p + BitVec.ofNat 64 (8 * words + i) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have tailGrant : TailAccess base mid nextSrc nextDst tail := by
    refine tail_access_of_layout (words_image wordGrant) ?_ ?_ ?_ ?_
    · intro i inTail
      rw [show nextSrc + BitVec.ofNat 64 i = _ from address src i]
      exact words_readable _ _ _ _ _ _ (layout.readable (8 * words + i) 1 (by omega))
    · intro i inTail
      rw [show nextDst + BitVec.ofNat 64 i = _ from address dst i]
      exact (words_canWrite m src dst _ words 1).trans (layout.writable (8 * words + i) 1 (by omega))
    · intro i inTail j jInTail
      rw [show nextSrc + BitVec.ofNat 64 i = _ from address src i,
        show nextDst + BitVec.ofNat 64 j = _ from address dst j]
      exact layout.disjoint (8 * words + i) (by omega) (8 * words + j) (by omega)
    · intro i inTail
      rw [show nextDst + BitVec.ofNat 64 i = _ from address dst i]
      exact layout.outside (8 * words + i) (by omega)
  exact ⟨wordGrant, tailGrant⟩

end Snappy.CompressBlock.ARM64
