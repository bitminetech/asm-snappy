import SnappyProofs.Baseline
import SnappyProofs.FrameCompressSize.X86_64Execution

namespace Snappy.FrameCompressSize.X86_64

/-- The x86-64 core contract for the recorded framed sizing image. -/
def expected : SnappyProofs.CoreContract CallState (List (List Access)) where
  entry := CallEntry
  runs := CompletedRun
  bound := fun _ => 11
  reference := ReferencePostcondition
  footprint := FramePostcondition
  abi := ABIPostcondition
  effects := EffectsPostcondition
  publicEq := PublicEq
  protectedEq := ProtectedEq
  sameOutcome := OutcomeEq

end Snappy.FrameCompressSize.X86_64
