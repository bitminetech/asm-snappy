import SnappyProofs.Compress.RISCV64ExpectedCore
import SnappyProofs.CompressBlock.RISCV64Cursor

noncomputable section

namespace Snappy.Compress.RISCV64

def expected : SnappyProofs.CoreContract Invocation (List Snappy.ReadLength.RISCV64.Event) :=
  expectedFor Snappy.CompressBlock.RISCV64.image

end Snappy.Compress.RISCV64
