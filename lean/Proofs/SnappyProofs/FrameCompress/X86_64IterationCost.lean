import SnappyProofs.FrameCompress.X86_64ChoiceInput

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.ReadLength.X86_64 (Access)

theorem LocalPath.linked_count {base : Val} {s t : Cpu} {seen : List (List Access)}
    (path : LocalPath base s t seen) :
    ∃ trace, LinkedPath base s t trace ∧ trace.length = seen.length := by
  obtain ⟨trace, linked, same⟩ := path.linked
  exact ⟨trace, linked, by simpa only [List.length_map] using congrArg List.length same⟩

theorem varintTrace_bound {base cursor : Val} {left fuel : Nat} :
    (varintTrace base cursor left fuel).length ≤ 8 * fuel := by
  induction fuel generalizing cursor left with
  | zero => simp [varintTrace]
  | succ fuel ih =>
    by_cases short : left < 128
    · simp [varintTrace, short, varintCheck, varintLast]
      omega
    · have rest := ih (cursor := cursor + 1#64) (left := left / 128)
      simp [varintTrace, short, varintCheck, varintMore]
      omega

private theorem copyTailTrace_bound (base src dst : Val) (kind : CopyKind) (n : Nat) :
    (copyTailTrace base src dst kind n).length = 8 * n + 2 := by
  induction n generalizing src dst with
  | zero => simp [copyTailTrace, gateAccess]
  | succ n ih =>
    simp only [copyTailTrace, List.length_append, ih]
    simp [gateAccess, copy_byte_trace]
    omega

theorem copyTrace_bound (base src dst : Val) (kind : CopyKind) (n : Nat) :
    (copyTrace base src dst kind n).length ≤ 8 * n + 4 := by
  induction n using Nat.strongRecOn generalizing src dst with
  | ind n ih =>
    rw [copyTrace]
    split
    · rw [List.length_append, copyTailTrace_bound]
      simp [gateAccess]
      omega
    · have n8 : n - 8 < n := by omega
      have next := ih (n - 8) n8 (src + 8#64) (dst + 8#64)
      simp [gateAccess, copy_word_trace]
      omega

theorem emitTrace_bound {s : Invocation} {cpu selected : Cpu} {kind : CopyKind} {n : Nat} :
    (emitTrace s.place.code cpu selected kind n).length ≤ 8 * n + 22 := by
  have copy := copyTrace_bound s.place.code (payloadSource selected kind) (selected.regs.rbp + 8#64) kind n
  have header : (packetHeaderTrace s.place.code selected kind).length ≤ 8 := by
    cases kind <;> simp [packetHeaderTrace, compressed_header_trace, uncompressed_header_trace]
  simp only [emitTrace, List.length_append]
  change 10 + (packetHeaderTrace s.place.code selected kind).length +
    (copyTrace s.place.code (payloadSource selected kind) (selected.regs.rbp + 8#64) kind n).length ≤ _
  omega

theorem encoder_bound_monotone {n m : Nat} (h : n ≤ m) :
    Snappy.CompressBlock.X86_64.callRetirementBound n ≤ Snappy.CompressBlock.X86_64.callRetirementBound m := by
  unfold Snappy.CompressBlock.X86_64.callRetirementBound Snappy.CompressBlock.X86_64.bodyRetirementBound
    Snappy.CompressBlock.X86_64.bodyRoundBound
  have a : 64 * n + 160 ≤ 64 * m + 160 := by omega
  have next := Nat.mul_le_mul a (Nat.add_le_add_right h 1)
  omega

end Snappy.FrameCompress.X86_64
