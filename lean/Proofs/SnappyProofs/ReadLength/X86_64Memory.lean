import SnappyProofs.ReadLength.X86_64Footprint

namespace Snappy.ReadLength.X86_64
open X86

theorem readAfterStore (m : Mem) (dst value address : Val) (count : Nat)
    (apart : ∀ i < count, address ≠ dst + BitVec.ofNat 64 i) :
    (m.writeN dst value count).read address = m.read address := by
  induction count generalizing m dst value with
  | zero => rfl
  | succ count ih =>
    rw [Mem.writeN, ih]
    · apply Mem.read_write_ne
      simpa using apart 0 (by omega)
    · intro i bound
      change address ≠ dst + 1#64 + BitVec.ofNat 64 i
      simpa only [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64] using
        apart (i + 1) (by omega)

theorem preservedMemory {s t : CallState} (entry : callEntry s) (ref : callReference s t) :
    ∀ a, ¬s.call.output.contains a 1 → t.cpu.mem.read a = s.cpu.mem.read a := by
  intro a outside
  unfold callReference at ref
  cases h : SnappyReference.readLength s.call.bytes with
  | none =>
    simp only [h] at ref
    rw [ref.2]
  | some pair =>
    obtain ⟨n, used⟩ := pair
    simp only [h] at ref
    have noAlias : ∀ i < 16, a ≠ s.call.output.base + BitVec.ofNat 64 i := by
      intro i hi same
      have inside := containsOffset entry.outputValid (offset := i) (width := 1)
        (by have size := entry.outputSize; omega) (by decide)
      exact outside (same.symm ▸ inside)
    rw [ref.2]
    change ((s.cpu.mem.writeN s.call.output.base (BitVec.ofNat 64 n) 8).writeN
      (s.call.output.base + 8#64) (BitVec.ofNat 64 used) 8).read a = _
    rw [readAfterStore, readAfterStore]
    · intro i hi
      exact noAlias i (by omega)
    · intro i hi
      have apart := noAlias (8 + i) (by omega)
      simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using apart

private theorem readWrittenByte (m₁ m₂ : Mem) (dst value : Val) (n i : Nat)
    (small : n ≤ 2 ^ 64) (written : i < n) :
    (m₁.writeN dst value n).read (dst + BitVec.ofNat 64 i) =
    (m₂.writeN dst value n).read (dst + BitVec.ofNat 64 i) := by
  induction n generalizing m₁ m₂ dst value i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      have apart : ∀ j < n, dst ≠ dst + 1#64 + BitVec.ofNat 64 j := by
        intro j hj same
        have same' : dst + 0#64 = dst + (1#64 + BitVec.ofNat 64 j) := by
          rw [BitVec.add_zero, ← BitVec.add_assoc]
          exact same
        have bits := (BitVec.add_right_inj dst).mp same'
        have num := congrArg BitVec.toNat bits
        simp only [BitVec.toNat_ofNat, BitVec.toNat_add] at num
        omega
      change (m₁.writeN dst value (n + 1)).read (dst + 0#64) =
        (m₂.writeN dst value (n + 1)).read (dst + 0#64)
      simp only [BitVec.add_zero, Mem.writeN]
      have one : (1 : Val) = 1#64 := by decide +kernel
      rw [one, readAfterStore _ _ _ _ _ apart, readAfterStore _ _ _ _ _ apart]
      simp only [Mem.read_write_same]
    | succ i =>
      rw [BitVec.ofNat_add]
      have pointer : dst + (BitVec.ofNat 64 i + BitVec.ofNat 64 1) =
          dst + 1#64 + BitVec.ofNat 64 i := by ac_rfl
      rw [pointer, Mem.writeN, Mem.writeN]
      exact ih _ _ _ _ _ (by omega) (by omega)

theorem samePublishedWords (m₁ m₂ : Mem) (output value used : Val) :
    let publish (m : Mem) := (m.writeSize .q output value).writeSize .q (output + 8#64) used
    (publish m₁).readSize .q output = (publish m₂).readSize .q output ∧
      (publish m₁).readSize .q (output + 8#64) = (publish m₂).readSize .q (output + 8#64) := by
  constructor
  · apply Mem.readN_congr
    intro i hi
    change i < 8 at hi
    change ((m₁.writeN output value 8).writeN (output + 8#64) used 8).read
        (output + BitVec.ofNat 64 i) =
      ((m₂.writeN output value 8).writeN (output + 8#64) used 8).read
        (output + BitVec.ofNat 64 i)
    have apart : ∀ j < 8, output + BitVec.ofNat 64 i ≠ output + 8#64 + BitVec.ofNat 64 j := by
      intro j hj same
      rw [BitVec.add_assoc] at same
      have bits := (BitVec.add_right_inj output).mp same
      have num := congrArg BitVec.toNat bits
      simp only [BitVec.toNat_ofNat, BitVec.toNat_add] at num
      omega
    rw [readAfterStore _ _ _ _ _ apart, readAfterStore _ _ _ _ _ apart]
    exact readWrittenByte m₁ m₂ output value 8 i (by decide) hi
  · apply Mem.readN_congr
    intro i hi
    exact readWrittenByte (m₁.writeSize .q output value) (m₂.writeSize .q output value)
      (output + 8#64) used 8 i (by decide) hi

end Snappy.ReadLength.X86_64
