import SnappyProofs.Uncompress.ARM64Observation
import SnappyProofs.Uncompress.ARM64PublicTrace
import SnappyProofs.ReadLength.ARM64Equal
import SnappyProofs.UncompressBlock.ARM64Equal

namespace Snappy.Uncompress.ARM64

theorem _root_.ARM64.snappy_uncompress.equal : SnappyProofs.Equal expected := by
  let verified : CalleeProofs := ⟨_root_.ARM64.snappy_read_length.equal, _root_.ARM64.snappy_uncompress_block.equal⟩
  refine ⟨terminates verified, completed_correct verified, completed_public_trace verified, ?_⟩
  intro left right lf rf ln rn lt rt le re same lrun rrun
  obtain ⟨count, trace⟩ := completed_public_trace verified le re same.view lrun rrun
  exact ⟨count, trace, same_reference_result same lrun rrun
    (completed_correct verified le lrun).2.1 (completed_correct verified re rrun).2.1⟩

end Snappy.Uncompress.ARM64
