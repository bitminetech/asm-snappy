import SnappyProofs.UncompressBlock.ARM64LengthBytes

namespace Snappy.UncompressBlock.ARM64

open Arm64

structure LengthWork (initial current : State) (consumed : Nat) (seen remaining : List UInt8) : Prop where
  running : current.status = .Running
  source : current.regs.regs 2#5 = sourceBase initial + BitVec.ofNat 64 consumed
  accumulator : current.regs.regs 9#5 = lengthBits seen
  byteCount : current.regs.regs 10#5 = BitVec.ofNat 64 remaining.length
  shift : current.regs.regs 12#5 = BitVec.ofNat 64 (8 * seen.length)
  size : seen.length + remaining.length ≤ 4
  extent : consumed + remaining.length ≤ sourceSize initial
  bytes : ∀ index (inside : index < remaining.length),
    current.mem.read8 (sourceBase initial + BitVec.ofNat 64 (consumed + index)) =
      (remaining[index]'inside).toBitVec
  outside : CellsUnchangedOutsideOutput initial current

/-- Read all remaining bytes of a guarded long literal length. The load order
and register accumulator match the little-endian metadata field. -/
theorem replay_long_metadata {initial : State} (entry : CallEntry initial) (remaining : List UInt8)
    {current : State} {consumed : Nat} {seen : List UInt8} (notEmpty : remaining ≠ [])
    (work : LengthWork initial current consumed seen remaining)
    (pc : current.pc = initial.pc + 84#64) :
    ∃ final trace, MetadataRun initial.pc (6 * remaining.length) trace (remaining.map fun byte => byte.toBitVec.zeroExtend 64) current final ∧
      final.pc = initial.pc + 108#64 ∧
      final.regs.regs 2#5 = sourceBase initial + BitVec.ofNat 64 (consumed + remaining.length) ∧
      final.regs.regs 9#5 = lengthBits (seen ++ remaining) ∧
      final.mem = current.mem ∧ final.status = .Running ∧
      (∀ index : BitVec 5, index ≠ 2#5 → index ≠ 9#5 → index ≠ 10#5 →
        index ≠ 11#5 → index ≠ 12#5 → final.regs.regs index = current.regs.regs index) := by
  induction remaining generalizing current consumed seen with
  | nil => contradiction
  | cons byte rest ih =>
    have loaded := loaded_outside_output entry work.outside
    have sourceFits := work.extent
    have space := work.size
    have readable : current.mem.canRead (current.regs.regs 2#5) 1 = true := by
      rw [work.source]
      exact source_range_readable entry work.outside (by simp only [List.length_cons] at sourceFits; omega)
    obtain ⟨next, firstTrace, replay, target, source, accumulator, counter, shift, memory, running, stable⟩ :=
      replay_long_length_step work.running loaded pc readable
    have nextByte : current.mem.read8 (current.regs.regs 2#5) = byte.toBitVec := by
      rw [work.source]
      have head := work.bytes 0 (by simp)
      change current.mem.read8 (sourceBase initial + BitVec.ofNat 64 consumed) = byte.toBitVec at head
      exact head
    rw [nextByte] at replay
    have shiftSmall : 8 * seen.length < 64 := by simp only [List.length_cons] at space; omega
    have shiftBits : (current.regs.regs 12#5).toNat % 64 = 8 * seen.length := by
      rw [work.shift, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * seen.length < 2 ^ 64),
        Nat.mod_eq_of_lt shiftSmall]
    have nextValue : next.regs.regs 9#5 = lengthBits (seen ++ [byte]) := by
      rw [accumulator, longLengthValue, nextByte, shiftBits, work.accumulator, length_bits_snoc]
    have nextSource : next.regs.regs 2#5 = sourceBase initial + BitVec.ofNat 64 (consumed + 1) := by
      rw [source, work.source, BitVec.ofNat_add, BitVec.add_assoc]
    by_cases done : rest = []
    · subst rest
      have finish : next.pc = initial.pc + 108#64 := by simp [target, work.byteCount]
      exact ⟨next, firstTrace, replay, finish, nextSource, nextValue, memory, running, stable⟩
    · have nonzero : current.regs.regs 10#5 ≠ 1#64 := by
        intro one
        have short : (byte :: rest).length < 2 ^ 64 := by omega
        rw [work.byteCount] at one
        have lengths := congrArg BitVec.toNat one
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt short] at lengths
        have restEmpty : rest.length = 0 := by change rest.length + 1 = 1 at lengths; omega
        exact done (List.length_eq_zero_iff.mp restEmpty)
      have again : next.pc = initial.pc + 84#64 := by simp [target, nonzero]
      have restWork : LengthWork initial next (consumed + 1) (seen ++ [byte]) rest := by
        refine ⟨running, nextSource, nextValue, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [counter, work.byteCount]
          change BitVec.ofNat 64 (rest.length + 1) - BitVec.ofNat 64 1 = _
          rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by decide : 1 < 2 ^ 64) (by omega), Nat.add_sub_cancel]
        · rw [shift, work.shift, List.length_append, List.length_singleton, Nat.mul_add,
            BitVec.ofNat_add]
        · simp only [List.length_append, List.length_cons, List.length_nil] at *
          omega
        · simp only [List.length_cons] at sourceFits
          omega
        · intro index valid
          rw [memory, Nat.add_assoc, Nat.add_comm 1 index]
          have byteValue := work.bytes (index + 1) (by simpa using valid)
          change current.mem.read8 (sourceBase initial + BitVec.ofNat 64 (consumed + (index + 1))) =
            (rest[index]'valid).toBitVec at byteValue
          exact byteValue
        · intro address outside
          rw [memory]
          exact work.outside address outside
      obtain ⟨final, tailTrace, tailPath, finish, totalSource, value, finalMemory, finalLive, safeRegs⟩ :=
        ih done restWork again
      refine ⟨final, firstTrace ++ tailTrace, ?_, finish, ?_, ?_, finalMemory.trans memory,
        finalLive, ?_⟩
      · simpa only [List.map_cons, List.singleton_append, List.length_cons, Nat.mul_succ, Nat.add_comm] using replay.append tailPath
      · have total : consumed + 1 + rest.length = consumed + (byte :: rest).length := by
          simp only [List.length_cons]
          omega
        rw [totalSource, total]
      · simpa only [List.append_assoc, List.singleton_append] using value
      · intro index a b c d e
        exact (safeRegs index a b c d e).trans (stable index a b c d e)

end Snappy.UncompressBlock.ARM64
