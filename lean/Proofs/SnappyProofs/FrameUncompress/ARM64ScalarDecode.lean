import SnappyProofs.FrameUncompress.ARM64Environment
import SnappyProofs.FrameUncompress.ARM64CalleeTrace

namespace Snappy.FrameUncompress.ARM64

open Arm64

set_option maxRecDepth 4000
set_option maxHeartbeats 650000

theorem scalarWrapper : ∀ site : Site, (decoded site).any scalar = true := by decide +kernel

theorem scalarReader : ∀ site : Fin Snappy.ReadLength.Image.arm64Words.length,
    (decode Snappy.ReadLength.Image.arm64Words[site]).any scalar = true := by decide +kernel

theorem scalarBlock : ∀ site : Fin 95,
    (Snappy.UncompressBlock.ARM64.decoded site.val).any scalar = true := by decide +kernel

theorem scalarChecksum : ∀ site : Fin Snappy.Crc32c.ARM64.words.length,
    (decode Snappy.Crc32c.ARM64.words[site.val]).any scalar = true := by decide +kernel

end Snappy.FrameUncompress.ARM64
