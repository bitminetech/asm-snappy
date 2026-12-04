import SnappyProofs.FrameCompress.X86_64Loop
import SnappyProofs.FrameCompress.X86_64EmitPhase

namespace Snappy.FrameCompress.X86_64

private theorem frameCost_split (n : Nat) (more : 0 < n) :
    SnappyReference.frameBound n - 10 =
      8 + min n 65536 + (SnappyReference.frameBound (n - min n 65536) - 10) := by
  unfold SnappyReference.frameBound SnappyReference.frameDataChunkCount
  change 10 + n + 8 * ((n + 65536 - 1) / 65536) - 10 =
    8 + min n 65536 + (10 + (n - min n 65536) +
      8 * ((n - min n 65536 + 65536 - 1) / 65536) - 10)
  by_cases short : n ≤ 65536
  · rw [Nat.min_eq_left short]
    omega
  · rw [Nat.min_eq_right (by omega : 65536 ≤ n)]
    omega

theorem LoopReady.chunkCapacity {s : Invocation} {cpu : X86.Cpu} {position cursor : Nat}
    (state : LoopReady s cpu position cursor) (more : position < s.place.input.size) :
    cursor + (8 + nextWidth s position) +
        (SnappyReference.frameBound (remaining s (position + nextWidth s position)) - 10) ≤
      s.place.outputCapacity := by
  have width := nextWidth_fits state.processed
  have residual : remaining s (position + nextWidth s position) = remaining s position - nextWidth s position := by
    unfold remaining
    omega
  have fuel : 0 < remaining s position := by unfold remaining; omega
  have split := frameCost_split (remaining s position) fuel
  change SnappyReference.frameBound (remaining s position) - 10 =
    8 + nextWidth s position + (SnappyReference.frameBound (remaining s position - nextWidth s position) - 10) at split
  have room := state.room
  have formula (n : Nat) : 10 ≤ SnappyReference.frameBound n := by
    unfold SnappyReference.frameBound
    change 10 ≤ 10 + n + _
    omega
  have enough := formula (remaining s position)
  rw [residual]
  omega

theorem LoopReady.packetRoom {s : Invocation} {cpu : X86.Cpu} {position cursor : Nat}
    (state : LoopReady s cpu position cursor) (more : position < s.place.input.size) :
    cursor + 8 + nextWidth s position ≤ s.place.outputCapacity := by
  have useful := state.chunkCapacity more
  omega

end Snappy.FrameCompress.X86_64
