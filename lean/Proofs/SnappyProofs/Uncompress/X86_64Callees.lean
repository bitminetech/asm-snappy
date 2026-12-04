import SnappyProofs.Uncompress.X86_64ReadTransition
import SnappyProofs.UncompressBlock.X86_64Expected

namespace Snappy.Uncompress.X86_64

open X86
open SnappyProofs
open Snappy.UncompressBlock.X86_64 (CallEntry CallState Completed)

structure CalleeProofs : Prop where
  reader : Equal Snappy.ReadLength.X86_64.contract
  decoder : Equal Snappy.UncompressBlock.X86_64.expected

structure DecodeTransition (start finish : CallState) (steps : Nat)
    (trace : List (List Snappy.UncompressBlock.X86_64.Access)) : Prop where
  runs : Snappy.UncompressBlock.X86_64.expected.runs start finish steps trace
  bound : steps ≤ Snappy.UncompressBlock.X86_64.expected.bound start
  reference : Snappy.UncompressBlock.X86_64.expected.reference start finish
  footprint : Snappy.UncompressBlock.X86_64.expected.footprint start finish trace
  abi : Snappy.UncompressBlock.X86_64.expected.abi start finish
  effects : Snappy.UncompressBlock.X86_64.expected.effects start finish

theorem invoke_decoder (verified : CalleeProofs) {base : Val} (layout : Layout base)
    {initial : CallState} (entry : CallEntry initial) (pc : initial.cpu.rip = decoderBase base) :
    ∃ final count trace, DecodeTransition initial final count trace ∧
      Path base (decoderEvents trace) initial.cpu final.cpu := by
  obtain ⟨final, count, trace, run⟩ := verified.decoder.terminates initial entry
  obtain ⟨bound, reference, footprint, abi, effects⟩ := verified.decoder.correct entry run
  have actual := run.1.1
  rw [pc] at actual
  exact ⟨final, count, trace, ⟨run, bound, reference, footprint, abi, effects⟩, link_decoder layout actual⟩

end Snappy.Uncompress.X86_64
