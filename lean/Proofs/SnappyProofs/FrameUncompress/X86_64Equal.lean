import SnappyProofs.FrameUncompress.X86_64Functional
import SnappyProofs.FrameUncompress.X86_64Outcome

namespace Snappy.FrameUncompress.X86_64

open Snappy.ReadLength.X86_64 (Access)

private theorem checkedRun {start finish : Invocation} {steps : Nat} {trace : List (List Access)}
    (entry : Entry start) (run : Runs start finish steps trace) :
    FunctionSchedule start trace ∧ steps ≤ 72 + 780 * start.place.bytes.size + 19 * start.place.length ∧
      ReferenceAt start finish.cpu ∧ Footprint start finish trace ∧ ABI start finish ∧ Effects start finish := by
  obtain ⟨final, observed, validated, schedule, owned, bound, reference, abi, effects, cells⟩ :=
    verifiedFunction entry
  obtain ⟨sameFinal, sameCount, sameTrace⟩ := run.deterministic entry validated
  rw [sameFinal, sameCount, sameTrace]
  exact ⟨schedule, bound, reference, ownsFootprint owned cells, abi, effects⟩

theorem equal : SnappyProofs.Equal expected where
  terminates := by
    intro start entry
    obtain ⟨final, trace, run, _⟩ := verifiedFunction entry
    exact ⟨{start with cpu := final}, trace.length, trace, run⟩
  correct := by
    intro start finish steps trace entry run
    exact (checkedRun entry run).2
  publicTrace := by
    intro left right finalL finalR stepsL stepsR traceL traceR entryL entryR shared runL runR
    have same := functionSchedulePublic entryL entryR shared.placement
      (checkedRun entryL runL).1 (checkedRun entryR runR).1
    exact ⟨runL.2.1.trans ((congrArg List.length same).trans runR.2.1.symm), same⟩
  isolated := by
    intro left right finalL finalR stepsL stepsR traceL traceR entryL entryR shared runL runR
    have a := checkedRun entryL runL
    have b := checkedRun entryR runR
    have same := functionSchedulePublic entryL entryR shared.placement a.1 b.1
    exact ⟨runL.2.1.trans ((congrArg List.length same).trans runR.2.1.symm), same,
      referenceOutcome shared runL runR a.2.2.1 b.2.2.1⟩

end Snappy.FrameUncompress.X86_64
