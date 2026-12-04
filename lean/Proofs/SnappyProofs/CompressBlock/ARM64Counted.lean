import SnappyProofs.CompressBlock.ARM64LayoutSpec
import SnappyProofs.CompressBlock.ARM64Trace

namespace Snappy.CompressBlock.ARM64

open Arm64

/-- The exact prefix count adds to the remaining invocation count,
without counting instructions at the caller's continuation. -/
theorem CountedSteps.prepend {base : Addr} {s m t : State} {n count : Nat} {trace : List Access}
    (path : CountedSteps base s m n) (outside : ReturnOutside base s)
    (tail : Invocation base m t count trace) :
    ∃ log, Invocation base s t (n + count) log := by
  induction path with
  | refl => exact ⟨trace, by simpa only [Nat.zero_add] using tail⟩
  | @step before middle final n first path ih =>
    have outside' : ReturnOutside base middle := by
      intro i
      have lr : middle.readReg64 .lr = before.readReg64 .lr := first.abi.link
      rw [lr]
      exact outside i
    obtain ⟨log, invoked⟩ := ih outside' tail
    obtain ⟨extended, all⟩ := first.prepend outside invoked
    refine ⟨extended, ?_⟩
    rw [show (n + 1) + count = (n + count) + 1 by omega]
    exact all

theorem Within.prepend {base : Addr} {s m t : State} {limit count : Nat} {trace : List Access}
    (path : Within base s m limit) (outside : ReturnOutside base s)
    (tail : Invocation base m t count trace) :
    ∃ n log, Invocation base s t n log ∧ n ≤ limit + count := by
  obtain ⟨n, retired, bounded⟩ := path
  obtain ⟨log, run⟩ := CountedSteps.prepend retired outside tail
  exact ⟨n + count, log, run, by omega⟩

end Snappy.CompressBlock.ARM64
