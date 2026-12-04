import SnappyProofs.Compress.RISCV64EqualFor
import SnappyProofs.Compress.RISCV64ExactLayout
import SnappyProofs.CompressBlock.RISCV64Equal

noncomputable section

theorem RISCV64.snappy_compress.equal : SnappyProofs.Equal Snappy.Compress.RISCV64.expected :=
  Snappy.Compress.RISCV64.equalFor Snappy.Compress.RISCV64.exactRawLayout Snappy.CompressBlock.RISCV64.verified
