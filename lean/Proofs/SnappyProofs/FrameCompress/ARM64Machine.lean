import SnappyProofs.FrameCompress.ARM64LoopEffects

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access)
open Snappy.GetUncompressedLength.ARM64 (append_steps)

/-- Link the wrapper's local paths with the two exact leaf execution traces. -/
inductive MachinePath (base : Addr) : Nat → List Access → State → State → Prop where
  | wrapper (path : LocalPath base count trace before after) : MachinePath base count trace before after
  | checksum (pc : before.pc = crcBase base)
      (entry : Snappy.Crc32c.ARM64.CallInput before bytes)
      (path : Snappy.Crc32c.ARM64.CallResult before after bytes events) :
      MachinePath base events.length (Checksum.trace events) before after
  | block (path : Snappy.CompressBlock.ARM64.CallResult (blockBase base) before after bytes count events) :
      MachinePath base count (Encoder.trace events) before after
  | append (left : MachinePath base n xs before mid) (right : MachinePath base m ys mid after) :
      MachinePath base (n + m) (xs ++ ys) before after

theorem MachinePath.actual {base : Addr} {count : Nat} {trace : List Access} {before after : State}
    (run : MachinePath base count trace before after) : Steps (program base) before after := by
  induction run with
  | wrapper path => exact path.actual
  | checksum atCRC _ path => exact crc_steps (atCRC ▸ path.ran)
  | block path => exact encoder_steps path
  | append _ _ first second => exact append_steps first second

end Snappy.FrameCompress.ARM64
