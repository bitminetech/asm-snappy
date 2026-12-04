import SnappyProofs.FrameCompress.RISCV64Footprint

noncomputable section

set_option maxRecDepth 32000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event)

private theorem canonical {s final : Invocation} {n : Nat} {events : List Event}
    (entry : Entry rawImage s) (run : Runs s final n events) :
    ∃ after : Cursor s, FrameReplay s after events ∧ final.machine = after.machine ∧ n = events.length := by
  obtain ⟨after, trace, exactRun⟩ := execute_frame entry
  obtain ⟨machine, same⟩ := run.2.2.deterministic entry exactRun.live.2.2
  exact ⟨after, same ▸ exactRun, machine, run.2.1⟩

private theorem correct_run {s final : Invocation} {n : Nat} {trace : List Event}
    (entry : Entry rawImage s) (run : Runs s final n trace) :
    n ≤ instructionBound s ∧ Reference s final ∧ Footprint s final trace ∧ ABI s final ∧
      SystemRegistersAgree s.machine final.machine := by
  obtain ⟨after, was, machine, count⟩ := canonical entry run
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [count]
    exact was.bound
  · simp only [Reference, UnchangedByte, machine] at *
    exact was.result
  · have owned := verifiedFootprint entry was
    simp only [Footprint, observed, UnchangedByte, machine] at owned ⊢
    exact owned
  · have saved := was.abi
    simp only [ABI, observed, machine] at saved ⊢
    exact saved
  · rw [machine]
    exact was.effects

private theorem public_runs {s t left right : Invocation} {n m : Nat} {a b : List Event}
    (le : Entry rawImage s) (re : Entry rawImage t) (same : PublicEq s t)
    (one : Runs s left n a) (two : Runs t right m b) :
    n = m ∧ a = b ∧ SameOutcome left right := by
  obtain ⟨l, builtL, machineL, stepsL⟩ := canonical le one
  obtain ⟨r, builtR, machineR, stepsR⟩ := canonical re two
  obtain ⟨trace, output⟩ := frame_public le re same builtL builtR
  refine ⟨stepsL.trans ((congrArg List.length trace).trans stepsR.symm), trace, ?_⟩
  simp only [SameOutcome, observed, one.1, two.1, machineL, machineR] at output ⊢
  exact output

/-- Complete linked RV64 framed compression under the independent Linux entry contract. -/
theorem equal : SnappyProofs.Equal expected := by
  refine ⟨?_, correct_run, ?_, public_runs⟩
  · intro s entry
    obtain ⟨after, trace, run⟩ := execute_frame entry
    exact ⟨observed s after, trace.length, trace, run.live⟩
  · intro _ _ _ _ _ _ _ _ le re same one two
    obtain ⟨steps, trace, _⟩ := public_runs le re same one two
    exact ⟨steps,trace⟩

end Snappy.FrameCompress.RISCV64
