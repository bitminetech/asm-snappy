import SnappyProofs.CompressBlock.ARM64Expected
import SnappyProofs.CompressBlock.ARM64PublicTrace

namespace Snappy.CompressBlock.ARM64

open Arm64 SnappyProofs

theorem proveEqual : expected := by
  change SnappyProofs.Equal contract
  constructor
  · intro start entry
    obtain ⟨finish, _, count, trace, result⟩ := compress_call entry.grants
    exact ⟨⟨start.placement, finish⟩, count, trace, rfl, result.runs⟩
  · intro start finish count trace entry steps
    obtain ⟨bytes, result⟩ := compress_refinement entry.grants steps.2
    have n := result.reference.1
    rw [callInput_size] at n
    have abi := steps.2.abi
    refine ⟨result.bound, ?_, ?_, ⟨abi, steps.2.returnsToLink⟩, ?_⟩
    · exact ⟨result.running, result.success, bytes, result.reference,
        entry.output.symm ▸ result.output, by rw [entry.output, entry.cursor]; exact result.cursor⟩
    · refine ⟨entry.grants.access_footprint result.runs, bytes.size, n, ?_, ?_⟩
      · rw [entry.output, entry.cursor]
        exact result.cursor
      · rw [entry.output, entry.cursor]
        exact result.effects
    · have traceStep := congrArg State.trace abi.stable
      have fileState := congrArg State.fs abi.stable
      have oracleIndex := congrArg State.oracleIdx abi.stable
      exact ⟨traceStep, fileState, oracleIndex, steps.2.permissions⟩
  · intro left right leftFinal rightFinal leftN rightN leftTrace rightTrace ha hb views runA runB
    have startB : CallEntry left.placement.code right.cpu := by rw [views.1]; exact hb.grants
    have actualB : Invocation left.placement.code right.cpu rightFinal.cpu rightN rightTrace := by
      rw [views.1]
      exact runB.2
    exact public_trace ha.grants startB ha.isolation views.2 runA.2 actualB
  · intro left right leftFinal rightFinal leftN rightN leftTrace rightTrace ha hb views runA runB
    have startB : CallEntry left.placement.code right.cpu := by rw [views.1]; exact hb.grants
    have actualB : Invocation left.placement.code right.cpu rightFinal.cpu rightN rightTrace := by
      rw [views.1]
      exact runB.2
    obtain ⟨stepEq, traceEq, status, n, size, hi, hj, bytes⟩ :=
      public_outcome ha.grants startB ha.isolation views.2 runA.2 actualB
    refine ⟨stepEq, traceEq, status, n, ?_, ?_, ?_, ?_⟩
    · rw [runA.1, ha.sourceLength]
      exact size
    · rw [runA.1, ha.output, ha.cursor]
      exact hi
    · rw [runB.1, hb.output, hb.cursor]
      exact hj
    · rw [runA.1, runB.1, ha.output, hb.output]
      exact bytes

end Snappy.CompressBlock.ARM64

theorem ARM64.snappy_compress_block.equal : Snappy.CompressBlock.ARM64.expected :=
  Snappy.CompressBlock.ARM64.proveEqual
