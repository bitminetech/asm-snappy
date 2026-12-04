import SnappyProofs.UncompressBlock.X86_64LongField
import SnappyProofs.UncompressBlock.ARM64LengthBytes

namespace Snappy.UncompressBlock.X86_64

open X86

structure LengthWork (initial current : Cpu) (consumed : Nat) (seen remaining : List UInt8) : Prop where
  running : current.ms = none
  source : current.regs.rdx = sourceBase initial + BitVec.ofNat 64 consumed
  accumulator : current.regs.rdi = ARM64.lengthBits seen
  byteCount : current.regs.rsi = BitVec.ofNat 64 remaining.length
  shift : current.regs.rcx = BitVec.ofNat 64 (8 * seen.length)
  size : seen.length + remaining.length ≤ 4
  extent : consumed + remaining.length ≤ sourceSize initial
  bytes : ∀ index (inside : index < remaining.length),
    current.mem.read (sourceBase initial + BitVec.ofNat 64 (consumed + index)) =
      (remaining[index]'inside).toBitVec
  outside : CellsUnchangedOutsideOutput initial current

theorem replay_long_metadata {initial : CallState} (entry : CallEntry initial) (remaining : List UInt8)
    {current : Cpu} {consumed : Nat} {seen : List UInt8} (notEmpty : remaining ≠ [])
    (work : LengthWork initial.cpu current consumed seen remaining)
    (pc : current.rip = initial.cpu.rip + 83#64) :
    ∃ final trace, trace.length = 7 * remaining.length ∧ Traced initial.cpu.rip trace current final ∧
      (∀ prior, ScopedReads initial.cpu prior trace) ∧
      metadataTrace initial.cpu trace = remaining.map UInt8.toNat ∧
      final.rip = initial.cpu.rip + 103#64 ∧
      final.regs.rdx = sourceBase initial.cpu + BitVec.ofNat 64 (consumed + remaining.length) ∧
      final.regs.rdi = ARM64.lengthBits (seen ++ remaining) ∧
      final.mem = current.mem ∧ final.ms = none ∧
      (∀ register, register ≠ GPR.rax → register ≠ .rcx → register ≠ .rdx → register ≠ .rdi →
        register ≠ .rsi → final.regs.get register = current.regs.get register) := by
  induction remaining generalizing current consumed seen with
  | nil => contradiction
  | cons byte rest ih =>
    have disjoint : ∀ address, OutputByte initial.cpu address → ¬ CodeByte initial.cpu address :=
      fun address writable fetched => entry.outputSeparate address writable (.inl fetched)
    have loaded := image_kept entry.code work.outside disjoint
    have space := work.size
    have extent := work.extent
    have shiftSmall : 8 * seen.length < 32 := by
      simp only [List.length_cons] at space
      omega
    have readable : SourceByte initial.cpu current.regs.rdx := ⟨consumed, by simp only [List.length_cons] at extent; omega, work.source⟩
    obtain ⟨next, first, firstSize, replay, firstScope, firstMetadata, target, registers, memory, live⟩ :=
      replay_long_field_byte entry loaded pc work.running shiftSmall work.shift readable
    have nextByte : fieldByte current = byte.toBitVec.zeroExtend 64 := by
      unfold fieldByte
      rw [work.source]
      have head := work.bytes 0 (by simp)
      change current.mem.read (sourceBase initial.cpu + BitVec.ofNat 64 consumed) = byte.toBitVec at head
      rw [head]
    have headMetadata : metadataTrace initial.cpu first = [byte.toNat] := by
      rw [firstMetadata, readN_one_nat, work.source]
      have head := work.bytes 0 (by simp)
      change current.mem.read (sourceBase initial.cpu + BitVec.ofNat 64 consumed) = byte.toBitVec at head
      rw [work.outside.read_eq _ (fun writable => entry.outputSeparate _ writable
        (.inr (.inr (.inr (.inl ⟨consumed, by simp only [List.length_cons] at extent; omega, rfl⟩))))) ] at head
      rw [head]
      rfl
    have nextValue : next.regs.rdi = ARM64.lengthBits (seen ++ [byte]) := by
      rw [registers]
      change current.regs.rdi ||| (fieldByte current <<< (8 * seen.length)) = _
      rw [nextByte, work.accumulator, ARM64.length_bits_snoc]
    have nextSource : next.regs.rdx = sourceBase initial.cpu + BitVec.ofNat 64 (consumed + 1) := by
      rw [registers]
      change current.regs.rdx + 1#64 = _
      rw [work.source, BitVec.ofNat_add, BitVec.add_assoc]
    have stable (register : GPR) (a : register ≠ .rax) (b : register ≠ .rcx) (c : register ≠ .rdx)
        (d : register ≠ .rdi) (e : register ≠ .rsi) :
        next.regs.get register = current.regs.get register := by
      rw [registers]
      cases register <;> first | contradiction | rfl
    by_cases done : rest = []
    · subst rest
      have ending : current.regs.rsi = 1#64 := by rw [work.byteCount]; rfl
      have finish : next.rip = initial.cpu.rip + 103#64 := by rw [target]; simp only [ending, ite_true]
      exact ⟨next, first, firstSize, replay, firstScope, headMetadata, finish, nextSource, nextValue, memory, live, stable⟩
    · have nonzero : current.regs.rsi ≠ 1#64 := by
        intro one
        have short : (byte :: rest).length < 2 ^ 64 := by omega
        rw [work.byteCount] at one
        have lengths := congrArg BitVec.toNat one
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt short] at lengths
        have restEmpty : rest.length = 0 := by change rest.length + 1 = 1 at lengths; omega
        exact done (List.length_eq_zero_iff.mp restEmpty)
      have again : next.rip = initial.cpu.rip + 83#64 := by simp [target, nonzero]
      have nextWork : LengthWork initial.cpu next (consumed + 1) (seen ++ [byte]) rest := by
        refine ⟨live, nextSource, nextValue, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [registers]
          change current.regs.rsi - 1#64 = _
          rw [work.byteCount]
          change BitVec.ofNat 64 (rest.length + 1) - BitVec.ofNat 64 1 = _
          rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by decide : 1 < 2 ^ 64) (by omega), Nat.add_sub_cancel]
        · rw [registers]
          change BitVec.ofNat 64 (8 * seen.length + 8) = _
          rw [List.length_append, List.length_singleton, Nat.mul_add]
        · simp only [List.length_append, List.length_cons, List.length_nil] at *
          omega
        · simp only [List.length_cons] at extent
          omega
        · intro index valid
          rw [memory, Nat.add_assoc, Nat.add_comm 1 index]
          have byteValue := work.bytes (index + 1) (by simpa using valid)
          change current.mem.read (sourceBase initial.cpu + BitVec.ofNat 64 (consumed + (index + 1))) =
            (rest[index]'valid).toBitVec at byteValue
          exact byteValue
        · exact work.outside.relocate memory
      obtain ⟨final, tail, tailSize, tailPath, tailScope, tailMetadata, finish, totalSource, value, finalMemory, finalLive, safeRegs⟩ :=
        ih done nextWork again
      refine ⟨final, first ++ tail, ?_, replay.append tailPath, ScopedReads.append_any firstScope tailScope, ?_, finish, ?_, ?_, finalMemory.trans memory,
        finalLive, ?_⟩
      · simp only [List.length_append, firstSize, tailSize, List.length_cons, Nat.mul_succ, Nat.add_comm]
      · rw [metadataTrace_append, headMetadata, tailMetadata]
        rfl
      · have total : consumed + 1 + rest.length = consumed + (byte :: rest).length := by
          simp only [List.length_cons]
          omega
        rw [totalSource, total]
      · simpa only [List.append_assoc, List.singleton_append] using value
      · intro register a b c d e
        exact (safeRegs register a b c d e).trans (stable register a b c d e)

end Snappy.UncompressBlock.X86_64
