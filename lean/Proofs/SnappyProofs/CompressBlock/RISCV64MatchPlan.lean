import SnappyProofs.CompressBlock.RISCV64Match
import SnappyProofs.CompressBlock.RISCV64PublicInputs

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event)

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

theorem extensionTrace_public {left right : Call} (shared : PublicEq left right) (added x y : Nat) :
    extensionTrace left added x y = extensionTrace right added x y := by
  induction added generalizing x y with
  | zero => simp only [extensionTrace, extensionCheck, compareEvents, shared.code, shared.source, publicLength shared]
  | succ added ih =>
    simp only [extensionTrace, extensionCheck, compareEvents, incEvents, shared.code, shared.source, ih]

/-- Two matches at the same source and candidate positions have the
same maximal length and retired trace when their input bytes agree. -/
theorem Matched.publicAgreement {left right : Call} (le : Entry image left) (re : Entry image right)
    (shared : PublicEq left right) {position candidate lengthL lengthR : Nat} (prior : candidate < position)
    {a afterL : Cursor left} {b afterR : Cursor right} {traceL traceR : List Event}
    (first : Matched left a afterL position candidate lengthL traceL)
    (second : Matched right b afterR position candidate lengthR traceR) :
    lengthL = lengthR ∧ traceL = traceR := by
  have leftFit := first.within
  have rightFit := second.within
  have sameInput := publicLength shared
  have size : lengthL = lengthR := by
    by_cases grows : lengthL < lengthR
    · have stopped : position + lengthL ≠ left.input.length := by omega
      have unequal := first.maximal.resolve_left stopped
      have actual := second.matched lengthL grows
      rw [← sourceByte_public le re shared (by omega : candidate + lengthL < left.input.length),
        ← sourceByte_public le re shared (by omega : position + lengthL < left.input.length)] at actual
      exact (unequal actual).elim
    · by_cases shrinks : lengthR < lengthL
      · have stopped : position + lengthR ≠ right.input.length := by omega
        have unequal := second.maximal.resolve_left stopped
        have actual := first.matched lengthR shrinks
        rw [sourceByte_public le re shared (by omega : candidate + lengthR < left.input.length),
          sourceByte_public le re shared (by omega : position + lengthR < left.input.length)] at actual
        exact (unequal actual).elim
      · omega
  subst lengthR
  refine ⟨rfl, ?_⟩
  rw [first.exactTrace, second.exactTrace, extensionTrace_public shared, shared.code]

end Snappy.CompressBlock.RISCV64
