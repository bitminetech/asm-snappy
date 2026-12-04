import SnappyProofs.FrameCompress.ARM64Entry
import SnappyProofs.Crc32c.ARM64Image
import SnappyProofs.CompressBlock.ARM64Prefix

namespace Snappy.FrameCompress.ARM64

open Arm64

/-- The loader supplies the two linked calls and the checksum table. -/
structure CalleeImages (placement : Placement) (memory : Memory) : Prop where
  crc : Snappy.Crc32c.ARM64.ImageLoaded (crcBase placement.code) memory
  block : Snappy.CompressBlock.ARM64.HasImage (blockBase placement.code) memory

end Snappy.FrameCompress.ARM64
