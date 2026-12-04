import SnappyProofs.CompressBlock.X86_64TailCopy
import SnappyProofs.UncompressBlock.X86_64Memory

namespace Snappy.CompressBlock.X86_64

open X86

def DisjointSpans (src dst : Val) (count : Nat) : Prop :=
  ∀ i < count, ∀ j < count, src + BitVec.ofNat 64 i ≠ dst + BitVec.ofNat 64 j

structure CopyEffect (initial final : Mem) (src dst : Val) (count : Nat) : Prop where
  payload : ∀ i < count, final.read (dst + BitVec.ofNat 64 i) = initial.read (src + BitVec.ofNat 64 i)
  frame : ∀ loc, ¬ContainsByte dst count loc → final.read loc = initial.read loc

private theorem offsetSum (base : Val) (i j : Nat) :
    base + BitVec.ofNat 64 i + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

private theorem offsetInj {base : Val} {i j : Nat}
    (hi : i < 2 ^ 64) (hj : j < 2 ^ 64)
    (same : base + BitVec.ofNat 64 i = base + BitVec.ofNat 64 j) : i = j := by
  have values := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp same)
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using values

theorem CopyEffect.byte (m : Mem) (src dst : Val) :
    CopyEffect m (m.write dst (m.read src)) src dst 1 where
  payload i hi := by
    have z : i = 0 := by omega
    subst i
    simp
  frame a away := Mem.read_write_ne _ _ _ _ (fun eq =>
    away ⟨0, by decide, by simpa using eq⟩)

theorem CopyEffect.word (m : Mem) (src dst : Val) :
    CopyEffect m (m.writeSize .q dst (m.readSize .q src)) src dst 8 where
  payload i hi := Snappy.UncompressBlock.X86_64.read_copyN hi (by decide)
  frame a away := preserve_read_outside_writeN _ _ _ _ _ away

/-- After copying a prefix, the suffix uses the same original source
bytes because the complete source and destination spans are disjoint. -/
theorem CopyEffect.append {a b c : Mem} {src dst : Val} {head tail : Nat}
    (first : CopyEffect a b src dst head)
    (rest : CopyEffect b c (src + BitVec.ofNat 64 head) (dst + BitVec.ofNat 64 head) tail)
    (separated : DisjointSpans src dst (head + tail)) (fits : head + tail ≤ 2 ^ 64) :
    CopyEffect a c src dst (head + tail) := by
  constructor
  · intro i hi
    by_cases earlier : i < head
    · have keep : ¬ContainsByte (dst + BitVec.ofNat 64 head) tail (dst + BitVec.ofNat 64 i) := by
        rintro ⟨j, hj, hit⟩
        rw [offsetSum] at hit
        have same := offsetInj (by omega) (by omega) hit
        omega
      rw [rest.frame _ keep, first.payload i earlier]
    · let j := i - head
      have length : j < tail := by dsimp [j]; omega
      have combined : head + j = i := by dsimp [j]; omega
      have bytes := rest.payload j length
      rw [offsetSum, offsetSum, combined] at bytes
      have keep : ¬ContainsByte dst head (src + BitVec.ofNat 64 i) := by
        rintro ⟨k, hk, eq⟩
        exact separated i hi k (by omega) eq
      rw [bytes, first.frame _ keep]
  · intro loc outside
    have early : ¬ContainsByte dst head loc := by
      rintro ⟨i, hi, eq⟩
      exact outside ⟨i, by omega, eq⟩
    have late : ¬ContainsByte (dst + BitVec.ofNat 64 head) tail loc := by
      rintro ⟨i, hi, eq⟩
      rw [offsetSum] at eq
      exact outside ⟨head + i, by omega, eq⟩
    rw [rest.frame _ late, first.frame _ early]

theorem copyTailBytes_effect (m : Mem) (src dst : Val) (length : Nat)
    (disjoint : DisjointSpans src dst length) (fits : length ≤ 2 ^ 64) :
    CopyEffect m (copyTailBytes m src dst length) src dst length := by
  induction length generalizing m src dst with
  | zero => exact ⟨by intro i hi; omega, fun _ _ => rfl⟩
  | succ n ih =>
    have further : DisjointSpans (src + 1#64) (dst + 1#64) n := by
      intro i hi j hj
      change src + BitVec.ofNat 64 1 + BitVec.ofNat 64 i ≠
        dst + BitVec.ofNat 64 1 + BitVec.ofNat 64 j
      rw [offsetSum, offsetSum]
      exact disjoint (1 + i) (by omega) (1 + j) (by omega)
    have head := CopyEffect.byte m src dst
    have tail := ih (m.write dst (m.read src)) (src + 1#64) (dst + 1#64) further (by omega)
    have count : 1 + n = n + 1 := Nat.add_comm _ _
    have ready : DisjointSpans src dst (1 + n) := by simpa only [count] using disjoint
    have limit : 1 + n ≤ 2 ^ 64 := by omega
    have combined := head.append tail ready limit
    rw [count] at combined
    exact combined

end Snappy.CompressBlock.X86_64
