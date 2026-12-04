import SnappyProofs.FrameCompress.X86_64Public
import SnappyProofs.FrameCompress.X86_64Footprint
import SnappyProofs.CompressBlock.X86_64Equal

namespace Snappy.FrameCompress.X86_64

theorem equal : SnappyProofs.Equal expected where
  terminates := by
    intro start entry
    obtain ⟨finish, trace, observed⟩ := frame_compress_call entry
    exact ⟨finish, trace.length, trace, observed.execution⟩
  correct := by
    intro start finish steps trace entry run
    obtain ⟨n, checked⟩ := functional_determinism entry run
    exact ⟨n.symm ▸ checked.budget, checked.reference, checked.full_footprint entry, checked.abi, checked.effects⟩
  publicTrace := by
    intro a b u v n m l r e1 e2 view r1 r2
    have observed := call_relative Snappy.CompressBlock.X86_64.call_relative e1 e2 view r1 r2
    exact ⟨observed.1, observed.2.1⟩
  isolated := by
    intro a b u v n m l r e1 e2 shared r1 r2
    exact call_relative Snappy.CompressBlock.X86_64.call_relative e1 e2 shared.1 r1 r2

end Snappy.FrameCompress.X86_64
