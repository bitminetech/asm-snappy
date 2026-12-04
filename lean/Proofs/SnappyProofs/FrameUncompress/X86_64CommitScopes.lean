import SnappyProofs.FrameUncompress.X86_64DataScopes
import SnappyProofs.FrameUncompress.X86_64EnvelopeScopes
import SnappyProofs.FrameUncompress.X86_64FixedScopes
import SnappyProofs.FrameUncompress.X86_64ChecksumOwnership
import SnappyProofs.FrameUncompress.X86_64DataCommit

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)
open EthLib.Networking.Snappy (maskedCrc)

set_option maxRecDepth 27000 in
theorem commitScope {start : Invocation} (entry : Entry start) {s : Cpu} {prior bytes : ByteArray}
    (setup : Checksum.Setup start s (rawDest start.place prior.size) bytes)
    (past : List (List Access)) (sum : BitVec 32)
    (payload : PayloadWritten start.place prior.size bytes past)
    (expected : LocalWordWritten start.place 40 past) (width : LocalWordWritten start.place 56 past) :
    OwnsRows start.place past (commitEvents start.place prior bytes sum) := by
  unfold commitEvents
  apply OwnsRows.append (Checksum.bodyScope entry setup past sum payload.output payload.pointer payload.size expected)
  by_cases accepted : sum = (maskedCrc bytes).toBitVec
  · rw [ite_eq_left accepted]
    exact advanceChunkScope entry _ (width.extend _)
  · rw [ite_eq_right accepted]
    exact refusalScope entry _ .checksum

end Snappy.FrameUncompress.X86_64
