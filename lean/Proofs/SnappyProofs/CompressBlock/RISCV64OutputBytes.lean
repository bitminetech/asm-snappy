import SnappyProofs.CompressBlock.RISCV64Payload

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar

private theorem offsetDistinct (base : Addr) {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64)
    (different : i ≠ j) : base + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
  intro alias
  have indices := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp alias)
  apply different
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using indices

private theorem plusOffset (base : Addr) (offset width : Nat) :
    base + BitVec.ofNat 64 offset + BitVec.ofNat 64 width =
      base + BitVec.ofNat 64 (offset + width) := by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- Exact output interval contents and its memory frame. -/
structure OutputWrites (before after : Memory) (dest : Addr) (bytes : List UInt8) : Prop where
  bytesAt : ∀ i b, bytes[i]? = some b → after.read8 (dest + BitVec.ofNat 64 i) = b.toBitVec
  outside : ∀ addr, (∀ i < bytes.length, addr ≠ dest + BitVec.ofNat 64 i) →
    after.cells addr = before.cells addr

theorem OutputWrites.empty (m : Memory) (dest : Addr) : OutputWrites m m dest [] := by
  constructor
  · intro i b found; simp at found
  · intros; rfl

theorem OutputWrites.one (m : Memory) (dest : Addr) (value : UInt8) :
    OutputWrites m (m.write8 dest value.toBitVec) dest [value] := by
  constructor
  · intro i b found
    cases i with
    | zero =>
      have same : value = b := by simpa using found
      subst b
      simp [Arm64.Memory.read8, Arm64.Memory.write8]
    | succ i => simp at found
  · intro addr outside
    have apart : addr ≠ dest := by simpa using outside 0 (by simp)
    simp [Arm64.Memory.write8, apart]

theorem OutputWrites.append {m n final : Memory} {dest : Addr} {first rest : List UInt8}
    (prefixOut : OutputWrites m n dest first)
    (suffixOut : OutputWrites n final (dest + BitVec.ofNat 64 first.length) rest)
    (fits : first.length + rest.length ≤ 2 ^ 64) :
    OutputWrites m final dest (first ++ rest) := by
  constructor
  · intro i b found
    by_cases inside : i < first.length
    · have byteAt : first[i]? = some b := by
        rwa [List.getElem?_append_left inside] at found
      have same := suffixOut.outside (dest + BitVec.ofNat 64 i) (fun j jFit => by
        rw [plusOffset]
        exact offsetDistinct _ (by omega) (by omega) (by omega))
      unfold Arm64.Memory.read8 at ⊢
      rw [same]
      exact prefixOut.bytesAt i b byteAt
    · have higher : rest[i - first.length]? = some b := by
        rwa [List.getElem?_append_right (by omega)] at found
      have byteAt := suffixOut.bytesAt _ _ higher
      rw [plusOffset, Nat.add_sub_of_le (by omega)] at byteAt
      exact byteAt
  · intro address outside
    have beforeTail := suffixOut.outside address (fun i hi => by
      rw [plusOffset]
      exact outside _ (by simp only [List.length_append]; omega))
    exact beforeTail.trans (prefixOut.outside address
      (fun i hi => outside _ (by simp only [List.length_append]; omega)))

end Snappy.CompressBlock.RISCV64
