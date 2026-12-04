import SnappyProofs.UncompressBlock.RISCV64TransferLoop

namespace Snappy.UncompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar EthLib.Networking.Snappy

def ByteView (memory : Memory) (base : Addr) (bytes : ByteArray) : Prop :=
  ∀ index < bytes.size, memory.read8 (base + BitVec.ofNat 64 index) = bytes[index]!.toBitVec

private theorem nat_address_injective (base : Addr) {first second : Nat}
    (a : first < 2 ^ 64) (b : second < 2 ^ 64)
    (same : base + BitVec.ofNat 64 first = base + BitVec.ofNat 64 second) : first = second := by
  have value := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp same)
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] using value

private theorem write_next_view {memory : Memory} {base : Addr} {produced : ByteArray}
    (before : ByteView memory base produced) (short : produced.size < 2 ^ 64) (byte : UInt8) :
    ByteView (memory.write8 (base + BitVec.ofNat 64 produced.size) byte.toBitVec) base (produced.push byte) := by
  intro index initialized
  rw [ByteArray.size_push] at initialized
  by_cases last : index = produced.size
  · subst index
    rw [ByteArray.getElem!_push_eq]
    simp [Arm64.Memory.read8, Arm64.Memory.write8]
  · have earlier : index < produced.size := by omega
    have apart : base + BitVec.ofNat 64 index ≠ base + BitVec.ofNat 64 produced.size :=
      fun equality => last (nat_address_injective _ (by omega) short equality)
    rw [ByteArray.getElem!_push_lt _ _ _ earlier, ← before _ earlier]
    simp [Arm64.Memory.read8, Arm64.Memory.write8, apart]

theorem transfer_copy_reference {memory : Memory} {base : Addr} {produced : ByteArray} {offset : Nat}
    (initialized : ByteView memory base produced) (positive : 0 < offset) (within : offset ≤ produced.size)
    (count : Nat) (short : produced.size + count < 2 ^ 64) :
    ∃ result, copyBytes produced offset count = .ok result ∧ result.size = produced.size + count ∧
      ByteView (transferMemory memory (base + BitVec.ofNat 64 (produced.size - offset))
        (base + BitVec.ofNat 64 produced.size) count) base result := by
  induction count generalizing memory produced with
  | zero => exact ⟨produced, rfl, by simp, initialized⟩
  | succ count ih =>
    have countOffset : max offset 1 = offset := by omega
    have index : produced.size - offset < produced.size := by omega
    let byte := produced[produced.size - offset]!
    let extended := produced.push byte
    let updated := memory.write8 (base + BitVec.ofNat 64 produced.size) byte.toBitVec
    have bytes := write_next_view initialized (by omega) byte
    have size : extended.size = produced.size + 1 := ByteArray.size_push
    obtain ⟨result, reference, length, view⟩ := ih bytes (by rw [size]; omega) (by rw [size]; omega)
    have byteAt := initialized (produced.size - offset) index
    change memory.read8 (base + BitVec.ofNat 64 (produced.size - offset)) = byte.toBitVec at byteAt
    refine ⟨result, ?_, by rw [length, size]; omega, ?_⟩
    · simp only [copyBytes, countOffset, within, dite_true]
      have getByte : (produced[produced.size - offset]'index) = byte := by
        simp [byte, getElem!_pos produced (produced.size - offset) index]
      rw [getByte]
      exact reference
    · rw [transferMemory, byteAt]
      have advancedSource : produced.size - offset + 1 = extended.size - offset := by rw [size]; omega
      have advancedDest : produced.size + 1 = extended.size := size.symm
      have addOne (n : Nat) : BitVec.ofNat 64 n + (1 : Addr) = BitVec.ofNat 64 (n + 1) :=
        (BitVec.ofNat_add n 1).symm
      rw [BitVec.add_assoc, BitVec.add_assoc, addOne (produced.size - offset), addOne produced.size,
        advancedSource, advancedDest]
      exact view

theorem transfer_literal_reference {memory : Memory} {base source : Addr} {produced : ByteArray}
    (initialized : ByteView memory base produced) (literal : List UInt8)
    (readable : ∀ index (inside : index < literal.length),
      memory.read8 (source + BitVec.ofNat 64 index) = (literal[index]'inside).toBitVec)
    (separate : ∀ i < literal.length, ∀ j < literal.length,
      source + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 (produced.size + j))
    (short : produced.size + literal.length < 2 ^ 64) :
    ByteView (transferMemory memory source (base + BitVec.ofNat 64 produced.size) literal.length)
      base (produced ++ literal.toByteArray) := by
  induction literal generalizing memory produced source with
  | nil =>
    simpa [transferMemory] using initialized
  | cons byte rest ih =>
    let extended := produced.push byte
    let written := memory.write8 (base + BitVec.ofNat 64 produced.size) byte.toBitVec
    have size : extended.size = produced.size + 1 := ByteArray.size_push
    have field := readable 0 (by simp)
    rw [BitVec.add_zero, List.getElem_cons_zero] at field
    have remaining : ∀ index (inside : index < rest.length),
        written.read8 (source + 1#64 + BitVec.ofNat 64 index) = (rest[index]'inside).toBitVec := by
      intro index inside
      have different := separate (1 + index) (by simp; omega) 0 (by simp)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, Nat.add_zero] at different
      have sourceValue := readable (index + 1) (by simpa using inside)
      rw [BitVec.ofNat_add] at sourceValue
      have sameAddress : source + (BitVec.ofNat 64 index + 1#64) = source + 1#64 + BitVec.ofNat 64 index := by
        ac_rfl
      rw [sameAddress] at sourceValue
      have old : written.read8 (source + 1#64 + BitVec.ofNat 64 index) =
          memory.read8 (source + 1#64 + BitVec.ofNat 64 index) := by
        simp [written, Arm64.Memory.read8, Arm64.Memory.write8, different]
      rw [old]
      exact sourceValue
    have apart : ∀ i < rest.length, ∀ j < rest.length,
        source + 1#64 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 (extended.size + j) := by
      intro i fromInput j fromOutput
      have old := separate (1 + i) (by simp; omega) (1 + j) (by simp; omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at old
      rw [size, Nat.add_assoc]
      exact old
    have tail := ih (write_next_view initialized (by simp only [List.length_cons] at short; omega) byte) remaining apart
      (by rw [size]; simp only [List.length_cons] at short; omega)
    have concatenated : extended ++ rest.toByteArray = produced ++ (byte :: rest).toByteArray := by
      change (produced.push byte) ++ rest.toByteArray = _
      rw [← ByteArray.append_toByteArray_singleton, ByteArray.append_assoc]
      congr 1
      exact (List.toByteArray_append (l := [byte]) (l' := rest)).symm
    have addOne : BitVec.ofNat 64 produced.size + (1 : Addr) = BitVec.ofNat 64 (produced.size + 1) :=
      (BitVec.ofNat_add produced.size 1).symm
    rw [List.length_cons, transferMemory, field, BitVec.add_assoc, addOne, ← size]
    rw [← concatenated]
    exact tail

end Snappy.UncompressBlock.RISCV64
