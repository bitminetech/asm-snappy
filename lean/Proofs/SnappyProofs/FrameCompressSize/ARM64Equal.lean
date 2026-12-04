import SnappyProofs.FrameCompressSize.ARM64Expected

namespace ARM64.snappy_frame_compress_size

open Snappy.FrameCompressSize.ARM64

theorem equal : SnappyProofs.Equal expected where
  terminates := entry_has_completed_run
  correct := completed_run_correct
  publicTrace := completed_run_public
  isolated := completed_run_isolated

end ARM64.snappy_frame_compress_size
