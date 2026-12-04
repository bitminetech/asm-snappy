import SnappyProofs.UncompressBlock.X86_64PublicLiveEntry
import SnappyProofs.FrameUncompress.X86_64Compressed

namespace Snappy.FrameUncompress.X86_64

open X86 SnappyReference
open Snappy.ReadLength.X86_64 (Access Region)
open Snappy.UncompressBlock.X86_64 (Completed sourceBytes)

/-- Equality of the live decoder trace lifts through the fixed preamble,
ordered bounds checks, and argument rows. -/
theorem compressedPublic {left right : Invocation} (same : left.place = right.place)
    {used produced need : Nat} {encoded : List UInt8} {traceL traceR : List (List Access)}
    (leftPlan : CompressedSchedule left used produced need encoded traceL)
    (rightPlan : CompressedSchedule right used produced need encoded traceR)
    (publicDecode : ∀ {src dst : Region} {callL callR : Cpu}
      {retL retR : Snappy.UncompressBlock.X86_64.CallState} {coreL coreR},
      Decoder.Ready left callL src dst → Decoder.Ready right callR src dst →
      sourceBytes callL = sourceBytes callR →
      Completed (Decoder.decoderState left callL) retL.cpu coreL →
      Completed (Decoder.decoderState right callR) retR.cpu coreR → coreL = coreR) :
    traceL = traceR := by
  unfold CompressedSchedule at leftPlan rightPlan
  cases parsed : readLength encoded with
  | none =>
    rw [parsed] at leftPlan rightPlan
    rw [leftPlan, rightPlan, same]
  | some pair =>
    obtain ⟨declared, taken⟩ := pair
    rw [parsed] at leftPlan rightPlan
    by_cases refuse : 65536 < declared ∨ need < declared
    · simp only [ite_eq_left refuse] at leftPlan rightPlan
      rw [leftPlan, rightPlan, same]
    · simp only [ite_eq_right refuse] at leftPlan rightPlan
      obtain ⟨blockL, ⟨callL, retL, _, coreL, admittedL, bytesL, ranL, mapL⟩, outerL⟩ := leftPlan
      obtain ⟨blockR, ⟨callR, retR, _, coreR, admittedR, bytesR, ranR, mapR⟩, outerR⟩ := rightPlan
      have equal := publicDecode admittedL (by simpa only [same] using admittedR) (bytesL.trans bytesR.symm) ranL.1 ranR.1
      rw [outerL, outerR, mapL, mapR, equal, same]

theorem compressedPublicOfPlacement {left right : Invocation}
    (entryLeft : Entry left) (entryRight : Entry right) (same : left.place = right.place)
    {used produced need : Nat} {encoded : List UInt8} {traceL traceR : List (List Access)}
    (leftPlan : CompressedSchedule left used produced need encoded traceL)
    (rightPlan : CompressedSchedule right used produced need encoded traceR) :
    traceL = traceR := by
  apply compressedPublic same leftPlan rightPlan
  intro src dst callL callR retL retR coreL coreR leftReady rightReady sourceEqual ranL ranR
  apply Snappy.UncompressBlock.X86_64.publicTraceOfLiveCalls
    (Decoder.typedEntry entryLeft leftReady) (Decoder.typedEntry entryRight rightReady) _ ranL ranR
  have frame := congrArg Placement.frameStart same
  have code := congrArg Placement.code same
  apply Snappy.UncompressBlock.X86_64.liveCallEqOfLayout
  · exact leftReady.pc.trans ((congrArg blockBase code).trans rightReady.pc.symm)
  · exact leftReady.sourceDescriptor.trans ((congrArg (· + 8#64) frame).trans rightReady.sourceDescriptor.symm)
  · exact leftReady.outputDescriptor.trans ((congrArg (· + 24#64) frame).trans rightReady.outputDescriptor.symm)
  · exact leftReady.stack.trans (frame.trans rightReady.stack.symm)
  · exact leftReady.sourceAddress.trans rightReady.sourceAddress.symm
  · exact leftReady.sourceCount.trans rightReady.sourceCount.symm
  · exact leftReady.outputAddress.trans rightReady.outputAddress.symm
  · exact leftReady.outputCount.trans rightReady.outputCount.symm
  · exact sourceEqual
  · exact leftReady.returnWord.trans ((congrArg (· + 404#64) code).trans rightReady.returnWord.symm)

end Snappy.FrameUncompress.X86_64
