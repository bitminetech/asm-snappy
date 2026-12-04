import Arm64.Trusted.ISA.Decode
import SnappyModels.ReadLength

namespace Snappy.ReadLength.ARM64

/-- Every instruction word in the leaf's linked entry is accepted by the pinned ARM64 decoder. -/
theorem decodes : Image.arm64Words.all (fun word => (Arm64.decode word).isSome) = true := by
  decide +kernel

end Snappy.ReadLength.ARM64
