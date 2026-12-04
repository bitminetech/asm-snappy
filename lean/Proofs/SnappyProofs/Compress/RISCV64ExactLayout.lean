import SnappyProofs.Compress.RISCV64Expected
import SnappyProofs.Compress.RISCV64CalleeEntry

noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Snappy.Compress.RISCV64

theorem exactRawLayout : RawLayout Snappy.CompressBlock.RISCV64.image := by
  refine ⟨rfl, ?_⟩
  decide +kernel

end Snappy.Compress.RISCV64
