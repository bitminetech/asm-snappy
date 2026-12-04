import SnappyProofs.Uncompress.ARM64Machine
import SnappyProofs.ReadLength.ARM64Contract
import SnappyProofs.UncompressBlock.ARM64Expected

namespace Snappy.Uncompress.ARM64

open Arm64

structure CalleeProofs : Prop where
  reader : SnappyProofs.Equal Snappy.ReadLength.ARM64.contract
  decoder : SnappyProofs.Equal Snappy.UncompressBlock.ARM64.expected

abbrev ReaderState := Snappy.ReadLength.ARM64.CallState
abbrev ReaderEvent := Snappy.ReadLength.ARM64.Event

def readerAccess (event : ReaderEvent) : List Access :=
  ⟨.fetch, event.pc, 4⟩ ::
    (event.reads.map (fun a => ⟨.read, a.base, a.bytes⟩) ++
      event.writes.map (fun a => ⟨.write, a.base, a.bytes⟩))

theorem reader_machine {base : Addr} {initial final : ReaderState}
    {steps : Nat} {trace : List ReaderEvent} (run : Snappy.ReadLength.ARM64.callRuns initial final steps trace) :
    Steps (program base) initial.cpu final.cpu :=
  transport_steps run.2.2.2.2.machine

theorem block_machine {base : Addr} {initial final : State} {steps : Nat} {trace : List Access}
    (run : Snappy.UncompressBlock.ARM64.CompletedRun initial final steps trace) :
    Steps (program base) initial final :=
  transport_steps run.1.toSteps

theorem invoke_reader (verified : CalleeProofs) {base : Addr} {initial : ReaderState} (entry : Snappy.ReadLength.ARM64.callEntry initial) :
    ∃ final count trace, Steps (program base) initial.cpu final.cpu ∧
      Snappy.ReadLength.ARM64.callRuns initial final count trace ∧
      count ≤ 82 ∧ Snappy.ReadLength.ARM64.callReference initial final ∧
      Snappy.ReadLength.ARM64.callFootprint initial final trace ∧
      Snappy.ReadLength.ARM64.callABI initial final ∧ Snappy.ReadLength.ARM64.callEffects initial final := by
  obtain ⟨final, n, trace, run⟩ := verified.reader.terminates initial entry
  obtain ⟨bounded, result, footprint, abi, effects⟩ := verified.reader.correct entry run
  exact ⟨final, n, trace, reader_machine run, run, bounded, result, footprint, abi, effects⟩

theorem invoke_block (verified : CalleeProofs) {base : Addr} {initial : State} (entry : Snappy.UncompressBlock.ARM64.CallEntry initial) :
    ∃ final count trace, Steps (program base) initial final ∧
      Snappy.UncompressBlock.ARM64.CompletedRun initial final count trace ∧
      count ≤ (6 * Snappy.UncompressBlock.ARM64.outputSize initial + 500) *
        Snappy.UncompressBlock.ARM64.sourceSize initial + 11 ∧
      Snappy.UncompressBlock.ARM64.returnedReference initial final ∧
      Snappy.UncompressBlock.ARM64.PreservesAbi initial final := by
  obtain ⟨final, count, trace, run⟩ := verified.decoder.terminates initial entry
  obtain ⟨bound, reference, _, abi, _⟩ := verified.decoder.correct entry run
  exact ⟨final, count, trace, block_machine run, run, bound, reference, abi⟩

end Snappy.Uncompress.ARM64
