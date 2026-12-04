import SnappyProofs.FrameUncompress.ARM64CompressedBody
import SnappyProofs.FrameUncompress.ARM64Execution
import SnappyProofs.FrameUncompress.ARM64PathEffects
import SnappyProofs.FrameUncompress.ARM64Outcome

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access)

def observedChunks (origin : Invocation) : ChunkObserver := ChunkSchedule origin (BodySchedule origin)

theorem completed {origin : Invocation} (verified : CalleeProofs) (entry : Entry origin) :
    ∃ finish count trace, Executed origin finish count trace ∧ CallSchedule origin (observedChunks origin) trace :=
  executeFramedCall entry (assembleChunkStep entry (allBodySteps verified entry))

theorem completedCanonical (verified : CalleeProofs) {origin finish : Invocation} {count : Nat} {trace : List Access}
    (entry : Entry origin) (run : Runs origin finish count trace) :
    Executed origin finish count trace ∧ CallSchedule origin (observedChunks origin) trace := by
  obtain ⟨_, _, _, chosen, schedule⟩ := completed verified entry
  obtain ⟨rfl, rfl, rfl⟩ := Runs.deterministic entry run chosen.run
  exact ⟨chosen, schedule⟩

theorem executedCorrect {origin finish : Invocation} {count : Nat} {trace : List Access}
    (entry : Entry origin) (execution : Executed origin finish count trace) :
    count ≤ expected.bound origin ∧ ReferenceAt origin finish.cpu ∧ Footprint origin finish trace ∧
      ABI origin finish ∧ Effects origin finish := by
  have effects := pathEnvironment entry execution.run.2.2.2 (fun _ _ => rfl) execution.owned
  exact ⟨execution.bound, execution.reference, ownedFootprint execution.owned execution.memory, execution.abi,
    ⟨effects.permission, effects.traceEq, effects.filesystemEq, effects.oracleEq⟩⟩

theorem completedCorrect (verified : CalleeProofs) {origin finish : Invocation} {count : Nat} {trace : List Access}
    (entry : Entry origin) (run : Runs origin finish count trace) :
    count ≤ expected.bound origin ∧ ReferenceAt origin finish.cpu ∧ Footprint origin finish trace ∧
      ABI origin finish ∧ Effects origin finish := by
  exact executedCorrect entry (completedCanonical verified entry run).1

theorem completedPublic (verified : CalleeProofs) {left right leftFinal rightFinal : Invocation}
    {n m : Nat} {first second : List Access} (le : Entry left) (re : Entry right) (same : PublicEq left right)
    (runA : Runs left leftFinal n first) (runB : Runs right rightFinal m second) :
    n = m ∧ first = second ∧ OutcomeEq leftFinal rightFinal := by
  obtain ⟨executedA, scheduleA⟩ := completedCanonical verified le runA
  obtain ⟨executedB, scheduleB⟩ := completedCanonical verified re runB
  have trace : first = second := callSchedulePublic same
    (fun used out _ _ a b => chunkSchedulePublic same (bodySchedulePublic same le re) used out a b)
    scheduleA scheduleB
  have count := runA.2.2.2.fetch_count.symm.trans ((congrArg fetchCount trace).trans runB.2.2.2.fetch_count)
  exact ⟨count, trace, referenceOutcome same runA runB executedA.reference executedB.reference⟩

end Snappy.FrameUncompress.ARM64
