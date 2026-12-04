import SnappyProofs.UncompressBlock.ARM64Feed

namespace Snappy.UncompressBlock.ARM64

open Arm64

def spanWords (initial : State) : List Address :=
  [sourceBase initial, initial.mem.read64 (sourceSpan initial + 8), outputBase initial,
    initial.mem.read64 (outputSpan initial + 8)]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
theorem replay_prelude_metadata {initial : State} (entry : CallEntry initial) :
    ∃ trace, MetadataRun initial.pc 5 trace (spanWords initial) initial (evalPrelude initial) := by
  obtain ⟨trace, replay⟩ := replay_fixed_metadata (startIndex := 0) (initial := initial)
    (instructions := prelude) 5 (by decide)
    (fun index valid => by simpa only [Nat.zero_add] using prelude_decodes ⟨index, valid⟩) (by decide) (by
      intro index valid
      have state := prelude_prefix_state entry index (by omega)
      change (preludePrefix initial index).pc = _ ∧ _ ∧ _ at state
      refine ⟨state.2.1, state.2.2.symm ▸ entry.image, ?_⟩
      rw [Nat.zero_add]
      exact state.1)
  obtain ⟨in1, in2⟩ := can_read_split initial.mem (sourceSpan initial) 8 8 entry.sourceSpanReadable
  change initial.mem.canRead (initial.regs.regs 0#5) 8 = true at in1
  change initial.mem.canRead (initial.regs.regs 0#5 + 8#64) 8 = true at in2
  have words : prefixWords initial.pc 0 prelude initial 5 = spanWords initial := by
    simp [prefixWords, prelude, publicWords, evaluatePrefix, pairSize, MemWidth.bytes,
      Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
      State.advancePC, RegFile.write, RegFile.read, evalAddSub, evalLogical, shiftVal,
      in1, in2, spanWords, sourceSpan, sourceBase, outputSpan, outputBase, Memory.readSized]
  exact ⟨trace, words ▸ replay⟩

end Snappy.UncompressBlock.ARM64
