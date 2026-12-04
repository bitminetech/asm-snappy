import SnappyProofs.Uncompress.X86_64Outcome
import SnappyProofs.Uncompress.X86_64PublicTrace
import SnappyProofs.ReadLength.X86_64Equal
import SnappyProofs.UncompressBlock.X86_64Equal

namespace Snappy.Uncompress.X86_64

theorem _root_.X86_64.snappy_uncompress.equal : SnappyProofs.Equal expected := by
  let verified : CalleeProofs := ⟨_root_.X86_64.snappy_read_length.equal, _root_.X86_64.snappy_uncompress_block.equal⟩
  refine ⟨termination verified, completed_correct verified, completed_public_trace verified, ?_⟩
  intro left right lf rf ln rn lt rt le re same lrun rrun
  obtain ⟨count, trace⟩ := completed_public_trace verified le re same.publicFields lrun rrun
  exact ⟨count, trace, outcome_matches same lrun rrun
    (completed_correct verified le lrun).2.1 (completed_correct verified re rrun).2.1⟩

end Snappy.Uncompress.X86_64
