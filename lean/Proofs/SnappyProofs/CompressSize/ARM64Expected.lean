import SnappyProofs.Baseline
import SnappyProofs.CompressSize.ARM64

namespace Snappy.CompressSize.ARM64

/-- Contract for the ARM64 block size routine over its linked instruction words. -/
def expected : SnappyProofs.CoreContract Arm64.State (List Access) where
  entry := CallEntry
  runs := CompletedRun
  bound := fun _ => 15
  reference := ReferencePostcondition
  footprint := FramePostcondition
  abi := ABIPostcondition
  effects := EffectsPostcondition
  publicEq := PublicEq
  protectedEq := ProtectedEq
  sameOutcome := OutcomeEq

end Snappy.CompressSize.ARM64
