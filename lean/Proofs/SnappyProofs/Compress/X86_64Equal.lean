import SnappyProofs.Compress.X86_64Public
import SnappyProofs.CompressBlock.X86_64Equal

theorem X86_64.snappy_compress.equal : SnappyProofs.Equal Snappy.Compress.X86_64.expected :=
  Snappy.Compress.X86_64.equalWithVerifiedBlock Snappy.CompressBlock.X86_64.call_relative_tight
