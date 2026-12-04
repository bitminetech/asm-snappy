import SnappyProofs.FrameUncompress.X86_64DataBodyPublic
import SnappyProofs.FrameUncompress.X86_64DataStart
import SnappyProofs.FrameUncompress.X86_64DataCommit

namespace Snappy.FrameUncompress.X86_64

open Snappy.ReadLength.X86_64 (Access)

def dataPayloadRefusal : SnappyReference.Refusal → Refusal
  | .chunkLength => .chunkLength
  | .tooLong => .longOutput
  | _ => .corrupt

/-- A data chunk starts at the checksum-load row and ends at the next loop
header or the return epilogue. The descriptor geometry, chunk bytes, and
cursor determine the prefix and the checksum or refusal continuation. -/
def DataChunkSchedule (start : Invocation) (packed : Bool) (used width : Nat) (prior : ByteArray)
    (trace : List (List Access)) : Prop :=
  let body := used + 4
  let slack := start.place.length - prior.size
  ∃ payloadTrace,
    DataPayloadSchedule start packed (body + 4) (width - 4) prior.size payloadTrace ∧
    trace = dataPreludeEvents start.place (start.place.data + BitVec.ofNat 64 body) ++ payloadTrace ++
      match dataPayload start.place packed (body + 4) (width - 4) slack with
      | .ok bytes => commitEvents start.place prior bytes (payloadChecksum start.place body)
      | .error why => refusalEvents start.place.code (dataPayloadRefusal why)

theorem dataChunkPublic {left right : Invocation} (leftEntry : Entry left) (rightEntry : Entry right)
    (same : left.place = right.place) {packed : Bool} {used width : Nat} {prior : ByteArray}
    {traceL traceR : List (List Access)}
    (leftPlan : DataChunkSchedule left packed used width prior traceL)
    (rightPlan : DataChunkSchedule right packed used width prior traceR) :
    traceL = traceR := by
  rcases leftPlan with ⟨rowsL, planL, actualL⟩
  rcases rightPlan with ⟨rowsR, planR, actualR⟩
  have core := dataPayloadPublic leftEntry rightEntry same planL planR
  rw [actualL, actualR, core, same]

end Snappy.FrameUncompress.X86_64
