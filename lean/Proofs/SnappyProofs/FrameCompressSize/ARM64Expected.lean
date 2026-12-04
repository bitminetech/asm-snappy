import SnappyProofs.Baseline
import SnappyProofs.FrameCompressSize.ARM64

namespace Snappy.FrameCompressSize.ARM64

/-- The ARM64 core contract for the recorded framed sizing image. -/
def expected : SnappyProofs.CoreContract Arm64.State (List Access) where
  entry := CallEntry
  runs := CompletedRun
  bound := fun _ => 12
  reference := ReferencePostcondition
  footprint := FramePostcondition
  abi := ABIPostcondition
  effects := EffectsPostcondition
  publicEq := PublicEq
  protectedEq := ProtectedEq
  sameOutcome := OutcomeEq

end Snappy.FrameCompressSize.ARM64
