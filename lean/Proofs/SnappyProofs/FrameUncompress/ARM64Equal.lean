import SnappyProofs.FrameUncompress.ARM64Completed
import SnappyProofs.ReadLength.ARM64Equal
import SnappyProofs.UncompressBlock.ARM64Equal
import SnappyProofs.Crc32c.ARM64Equal

namespace Snappy.FrameUncompress.ARM64

private theorem linkedCallees : CalleeProofs :=
  ⟨Snappy.ReadLength.ARM64.equal, _root_.ARM64.snappy_uncompress_block.equal, _root_.ARM64.snappy_crc32c.equal⟩

theorem equalProof : SnappyProofs.Equal expected where
  terminates _ entry := by
    obtain ⟨finish, count, trace, execution, _⟩ := completed linkedCallees entry
    exact ⟨finish, count, trace, execution.run⟩
  correct := completedCorrect linkedCallees
  publicTrace le re same first second :=
    let result := completedPublic linkedCallees le re same first second
    ⟨result.1, result.2.1⟩
  isolated := completedPublic linkedCallees

end Snappy.FrameUncompress.ARM64

theorem ARM64.snappy_frame_uncompress.equal : SnappyProofs.Equal Snappy.FrameUncompress.ARM64.expected :=
  Snappy.FrameUncompress.ARM64.equalProof
