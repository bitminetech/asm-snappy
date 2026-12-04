import SnappyProofs.FrameUncompress.RISCV64EqualFor
import SnappyProofs.ReadLength.RISCV64Equal
import SnappyProofs.UncompressBlock.RISCV64Equal

noncomputable section

namespace RISCV64.snappy_frame_uncompress

theorem equal : SnappyProofs.Equal Snappy.FrameUncompress.RISCV64.expected :=
  Snappy.FrameUncompress.RISCV64.proveEqual
    RISCV64.snappy_read_length.equal RISCV64.snappy_uncompress_block.equal

end RISCV64.snappy_frame_uncompress
