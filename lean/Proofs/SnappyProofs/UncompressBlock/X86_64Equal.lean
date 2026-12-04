import SnappyProofs.UncompressBlock.X86_64Outcome
import SnappyProofs.UncompressBlock.X86_64Public

namespace X86_64.snappy_uncompress_block

open Snappy.UncompressBlock.X86_64

theorem equal : SnappyProofs.Equal expected := by
  constructor
  · intro initial entry
    obtain ⟨final, trace, run, _⟩ := replay_decode_call entry
    exact ⟨⟨final, initial.grants⟩, trace.length, trace, run, rfl, rfl⟩
  · intro initial final steps trace entry ran
    have result := completed_correct entry ran.1
    refine ⟨by rw [ran.2.1]; exact result.bounded, result.output, ⟨result.reads, ?_⟩,
      ⟨result.stack, ran.1.2, result.running, result.registers⟩, result.memory, ran.2.2⟩
    intro event present access listed lane inside
    have owned := completed_accesses entry ran.1 event present access listed lane inside
    have granted := completed_granted entry ran.1 event present access listed lane inside
    cases kind : access.kind <;> rw [kind] at owned granted <;> exact ⟨owned, granted⟩
  · intro left right leftFinal rightFinal leftSteps rightSteps leftTrace rightTrace entryA entryB equiv runA runB
    have same := public_trace entryA entryB equiv runA.1 runB.1
    exact ⟨runA.2.1.trans ((congrArg List.length same).trans runB.2.1.symm), same⟩
  · intro left right leftFinal rightFinal leftSteps rightSteps leftTrace rightTrace entryA entryB equiv runA runB
    obtain ⟨same, outcome⟩ := isolated_outcome entryA entryB equiv runA.1 runB.1
    exact ⟨runA.2.1.trans ((congrArg List.length same).trans runB.2.1.symm), same, outcome⟩

end X86_64.snappy_uncompress_block
