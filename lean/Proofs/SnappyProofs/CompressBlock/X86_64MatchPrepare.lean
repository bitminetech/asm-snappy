import SnappyProofs.CompressBlock.X86_64Literal

namespace Snappy.CompressBlock.X86_64

open X86

inductive MatchEntry (base : Val) (s : Cpu) : Prop where
  | literal (pc : s.rip = base + 190#64) (count : s.regs.r13.toNat < s.regs.r14.toNat)
  | adjacent (pc : s.rip = base + 311#64) (count : s.regs.r13 = s.regs.r14)

def pendingMatchLiteral (s : Cpu) : List UInt8 :=
  if s.regs.r13.toNat < s.regs.r14.toNat then literalOutput s else []

theorem pendingMatchLiteral_length {s : Cpu} (fit : literalCount s ≤ 65536) :
    (pendingMatchLiteral s).length ≤ literalCount s + 3 := by
  unfold pendingMatchLiteral
  split
  · rename_i positive
    have nonzero : 0 < literalCount s := by unfold literalCount; omega
    have bound := literal_header_max nonzero fit
    simp [literalOutput, spanBytes]
    omega
  · simp

/-- Only the search-found path has a nonempty pending literal.
A direct refresh match enters at the same extension with no literal. -/
theorem prepare_matched_copy {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (phase : MatchEntry base s)
    (canon : ∀ i < 864, canonical (base + BitVec.ofNat 64 i) = true)
    (fit : literalCount s ≤ 65536)
    (apart : ∀ i < literalCount s, ∀ j < literalCount s + 3,
      literalSource s + BitVec.ofNat 64 i ≠ s.regs.r10 + BitVec.ofNat 64 j)
    (code : ∀ j < literalCount s + 3, ∀ i < 864, base + BitVec.ofNat 64 i ≠ s.regs.r10 + BitVec.ofNat 64 j) :
    ∃ t n trace, Prefix base s t n trace ∧ n ≤ 8 * literalCount s + 17 ∧ t.rip = base + 311#64 ∧
      t.ms = none ∧ ImageLoaded base t.mem ∧ payloadSaved t.regs = payloadSaved s.regs ∧
      t.regs.r10 = s.regs.r10 + BitVec.ofNat 64 (pendingMatchLiteral s).length ∧
      WriteSpan s.mem t.mem s.regs.r10 (pendingMatchLiteral s) ∧
      DataTrace (ContainsByte (literalSource s) (literalCount s))
        (ContainsByte s.regs.r10 (pendingMatchLiteral s).length) trace ∧
      WrittenSpan trace s.regs.r10 (pendingMatchLiteral s).length := by
  cases phase with
  | literal pc positive =>
    rw [pendingMatchLiteral, ite_eq_left positive]
    exact emit_literal (offset := 190) (.inl rfl) image pc live canon positive fit apart code
  | adjacent pc same =>
    rw [pendingMatchLiteral, ite_eq_right (by rw [same]; omega)]
    refine ⟨s, 0, [], .done s, by omega, pc, live, image, rfl, ?_, WriteSpan.nil _ _, DataTrace.empty _ _, WrittenSpan.zero _ _⟩
    simp

end Snappy.CompressBlock.X86_64
