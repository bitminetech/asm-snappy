import SnappyProofs.FrameUncompress.X86_64CompressedPublic
import SnappyProofs.FrameUncompress.X86_64RawLimits

namespace Snappy.FrameUncompress.X86_64

open Snappy.ReadLength.X86_64 (Access)

/-- One unchecksummed data payload. The packet bytes and placement determine
whether to use the raw-copy rows or the fetched compressed decoder. -/
def DataPayloadSchedule (start : Invocation) (packed : Bool) (offset width produced : Nat)
    (trace : List (List Access)) : Prop :=
  let slack := start.place.length - produced
  if packed then CompressedSchedule start offset produced slack (inputPart start.place offset width) trace
  else trace = rawLimitEvents start.place width ++
    match rawLimitError width slack with
    | none => rawBodyEvents start.place offset width produced
    | some _ => []

theorem dataPayloadPublic {left right : Invocation} (leftEntry : Entry left) (rightEntry : Entry right)
    (same : left.place = right.place) {packed : Bool} {offset width produced : Nat}
    {traceL traceR : List (List Access)}
    (leftPlan : DataPayloadSchedule left packed offset width produced traceL)
    (rightPlan : DataPayloadSchedule right packed offset width produced traceR) :
    traceL = traceR := by
  cases packed
  · simp only [DataPayloadSchedule, Bool.false_eq_true, ite_false] at leftPlan rightPlan
    rw [leftPlan, rightPlan, same]
  · simp only [DataPayloadSchedule, ite_true] at leftPlan rightPlan
    exact compressedPublicOfPlacement leftEntry rightEntry same leftPlan
      (by simpa only [same] using rightPlan)

end Snappy.FrameUncompress.X86_64
