import SnappyProofs.FrameUncompress.ARM64BlockReplay
import SnappyProofs.FrameUncompress.ARM64LinkedBlockPublic

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access sourceBytes)

set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

structure PackedTrace (origin : Invocation) (source length previous produced : Nat)
    (elements : List UInt8) (flags : PState) (trace : List Access) : Prop where
  certificate : ∃ (start finish : State) (during leaf : List Access),
    BlockSlices origin start source length previous produced ∧
    BlockReplay origin start finish during leaf ∧
    sourceBytes (blockState origin.code start) = elements ∧ (blockState origin.code start).pstate = flags ∧
    trace = during ++ sequentialFetch origin.code [91]

theorem packedTracePublic {l r : Invocation} {source length previous produced : Nat} {elements : List UInt8}
    {flags : PState} {first second : List Access} (same : PublicEq l r) (le : Entry l) (re : Entry r)
    (left : PackedTrace l source length previous produced elements flags first)
    (right : PackedTrace r source length previous produced elements flags second) : first = second := by
  obtain ⟨ls, lf, lcall, ltrace, lparts, lreplay, lsource, lflags, lshape⟩ := left.certificate
  obtain ⟨rs, rf, rcall, rtrace, rparts, rreplay, rsource, rflags, rshape⟩ := right.certificate
  obtain ⟨_, lrun⟩ := lreplay.completed
  obtain ⟨_, rrun⟩ := rreplay.completed
  have geometry : ls.sp = rs.sp := by
    rw [liveFrameBase le lparts.frame, liveFrameBase re rparts.frame]
    simp only [frameRegion, same.stack]
  have equivalent := linkedBlockPublic same lparts rparts le re lreplay.input rreplay.input lrun rrun
    (lflags.trans rflags.symm) (lsource.trans rsource.symm)
  rw [lshape, rshape, lreplay.observed, rreplay.observed, blockSetupTraceActual lreplay.setup,
    blockSetupTraceActual rreplay.setup, geometry, same.code, equivalent.2]

end Snappy.FrameUncompress.ARM64
