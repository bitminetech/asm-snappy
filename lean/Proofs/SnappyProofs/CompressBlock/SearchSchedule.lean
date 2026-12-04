import Std

namespace Snappy.CompressBlock

/-- The compressor advances by at least one byte per probe and increases
its skip counter by the same distance. -/
structure SearchCursor (position skip : Nat) : Prop where
  positive : 0 < position
  advance : 32 ≤ skip
  cap : skip ≤ 32 + position

theorem SearchCursor.start {position : Nat} (positive : 0 < position) :
    SearchCursor position 32 :=
  ⟨positive, Nat.le_refl _, Nat.le_add_right _ _⟩

theorem SearchCursor.progress {position skip : Nat} (inv : SearchCursor position skip) :
    position < position + skip / 32 := by
  have minimum := inv.advance
  omega

theorem SearchCursor.step {position skip : Nat} (inv : SearchCursor position skip) :
    SearchCursor (position + skip / 32) (skip + skip / 32) := by
  obtain ⟨positive, minimum, bounded⟩ := inv
  exact ⟨by omega, by omega, by omega⟩

/-- Address arithmetic used by one admitted probe fits inside the word
even when the probe subsequently discovers that the scan has ended. -/
theorem SearchCursor.retirement_fits {n position skip : Nat}
    (inv : SearchCursor position skip) (within : position ≤ n) (span : n ≤ 65536) :
    position + skip / 32 < 2 ^ 64 ∧ skip + skip / 32 < 2 ^ 64 := by
  have cap := inv.cap
  omega

/-- A hash-table candidate is a strict predecessor, so the word
comparison and the next hash word remain inside the admitted span. -/
theorem probe_access {n current next candidate : Nat} (nFits : n ≤ 65536)
    (progress : current < next) (inside : next ≤ n - 15) (candidateBefore : candidate < current) :
    next + 4 ≤ n ∧ current + 4 ≤ n ∧ candidate + 4 ≤ n ∧ current < 2 ^ 16 := by omega

end Snappy.CompressBlock
