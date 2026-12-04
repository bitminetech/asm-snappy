import SnappyProofs.FrameCompressSize.X86_64Expected

namespace X86_64.snappy_frame_compress_size

open Snappy.FrameCompressSize.X86_64

theorem equal : SnappyProofs.Equal expected where
  terminates := by
    intro initial entry
    exact ⟨_, _, _, call_replay entry⟩
  correct := by
    intro initial final steps trace entry execution
    obtain ⟨finalEq, countEq, traceEq⟩ := call_deterministic entry execution
    rw [finalEq, countEq, traceEq]
    exact ⟨instruction_bound initial.cpu, call_correct entry⟩
  publicTrace := by
    intro left right leftFinal rightFinal leftSteps rightSteps leftTrace rightTrace
      leftEntry rightEntry publicInput leftRun rightRun
    obtain ⟨_, leftCount, leftAccesses⟩ := call_deterministic leftEntry leftRun
    obtain ⟨_, rightCount, rightAccesses⟩ := call_deterministic rightEntry rightRun
    rw [leftCount, leftAccesses, rightCount, rightAccesses]
    exact public_replay publicInput
  isolated := by
    intro left right leftFinal rightFinal leftSteps rightSteps leftTrace rightTrace
      leftEntry rightEntry hProtected leftRun rightRun
    obtain ⟨leftOut, leftCount, leftAccesses⟩ := call_deterministic leftEntry leftRun
    obtain ⟨rightOut, rightCount, rightAccesses⟩ := call_deterministic rightEntry rightRun
    rw [leftOut, leftCount, leftAccesses, rightOut, rightCount, rightAccesses]
    have publicInput := public_replay (ProtectedEq.public_view hProtected)
    exact ⟨publicInput.1, publicInput.2, isolated_outcome leftEntry rightEntry hProtected⟩

end X86_64.snappy_frame_compress_size
