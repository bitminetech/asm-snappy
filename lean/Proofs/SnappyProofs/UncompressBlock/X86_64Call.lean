import SnappyProofs.UncompressBlock.X86_64Abi
import SnappyProofs.UncompressBlock.X86_64Complete
import SnappyProofs.UncompressBlock.X86_64DecodeBody

namespace Snappy.UncompressBlock.X86_64

open X86

def Corresponds (initial final : Cpu) (output : Except SnappyReference.Refusal ByteArray) : Prop :=
  match output with
  | .ok bytes => final.regs.rax = 0 ∧ ByteView final.mem (outputBase initial) bytes
  | .error _ => final.regs.rax = 2

structure CallResult (initial : CallState) (final : Cpu) (trace : List (List Access)) : Prop where
  metadata : metadataTrace initial.cpu trace = sourceMetadata initial.cpu 0 0 (sourceSize initial.cpu)
  bounded : trace.length ≤ 556 * sourceSize initial.cpu + 13
  reads : ScopedReads initial.cpu [] trace
  output : Corresponds initial.cpu final (reference initial.cpu)
  memory : CellsUnchangedOutsideOutput initial.cpu final
  outputGeometry : final.regs.rax = 0 → final.regs.r9 = outputBase initial.cpu ∧
    final.regs.r10 = outputBase initial.cpu + BitVec.ofNat 64 (outputSize initial.cpu)
  stack : final.regs.rsp = initial.cpu.regs.rsp + 8
  registers : preserved final = preserved initial.cpu
  running : final.ms = none

private theorem link_unchanged {initial : CallState} {current : Cpu}
    (entry : CallEntry initial) (outside : CellsUnchangedOutsideOutput initial.cpu current) :
    current.mem.readSize .q initial.cpu.regs.rsp = callerLink initial.cpu := by
  apply readSize_eq_of_outside outside
  intro index valid written
  exact entry.outputSeparate _ written (.inr (.inr (.inr (.inr ⟨index, valid, rfl⟩))))

/-- Execute the linked x86-64 decoder from borrowed spans through the return
instruction. Successful bytes and refusal status agree with EthLib. -/
theorem replay_decode_call {initial : CallState} (entry : CallEntry initial) :
    ∃ final trace, Completed initial final trace ∧ CallResult initial final trace := by
  obtain ⟨body, sourceTrace, bodyBound, steps, bodyScope, bodyMetadata, result⟩ := replay_decode_body entry
  cases expected : reference initial.cpu with
  | error reason =>
    rw [expected] at result
    change AtRefusal initial.cpu body at result
    obtain ⟨refusalPC, live, outside, stack⟩ := result
    have image := image_kept entry.code outside
      (fun address written fetched => entry.outputSeparate address written (.inl fetched))
    obtain ⟨final, suffix, tailLen, last, retScope, retMetadata, callerPC, status, pop, memory, running⟩ :=
      replay_corrupt entry refusalPC image live stack (link_unchanged entry outside)
    have executed := steps.append last
    refine ⟨final, sourceTrace ++ suffix, ⟨executed, callerPC⟩,
      ⟨by simp [metadataTrace_append, bodyMetadata, retMetadata],
        by rw [List.length_append, tailLen]; omega, bodyScope.append (retScope _), ?_, ?_, ?_, pop, executed.preserved, running⟩⟩
    · rw [expected]
      exact status
    · exact outside.relocate memory
    · rw [status]; intro impossible; contradiction
  | ok output =>
    rw [expected] at result
    change body.rip = initial.cpu.rip + 376#64 ∧ body.ms = none ∧
      CellsUnchangedOutsideOutput initial.cpu body ∧ ByteView body.mem (outputBase initial.cpu) output ∧
      body.regs.rsp = initial.cpu.regs.rsp ∧ body.regs.r9 = outputBase initial.cpu ∧
      body.regs.r10 = outputBase initial.cpu + BitVec.ofNat 64 (outputSize initial.cpu) at result
    obtain ⟨successPC, live, outside, bytes, stack, outStart, outEnd⟩ := result
    have image := image_kept entry.code outside
      (fun address written fetched => entry.outputSeparate address written (.inl fetched))
    obtain ⟨final, suffix, tailLen, last, retScope, retMetadata, callerPC, status, pop, memory, running, sameStart, sameEnd⟩ :=
      replay_ok entry successPC image live stack (link_unchanged entry outside)
    have executed := steps.append last
    refine ⟨final, sourceTrace ++ suffix, ⟨executed, callerPC⟩,
      ⟨by simp [metadataTrace_append, bodyMetadata, retMetadata],
        by rw [List.length_append, tailLen]; omega, bodyScope.append (retScope _), ?_, ?_, ?_, pop, executed.preserved, running⟩⟩
    · rw [expected]
      change final.regs.rax = 0 ∧ ByteView final.mem (outputBase initial.cpu) output
      rw [memory]
      exact ⟨status, bytes⟩
    · exact outside.relocate memory
    · exact fun _ => ⟨sameStart.trans outStart, sameEnd.trans outEnd⟩

theorem completed_correct {initial : CallState} {final : Cpu} {trace : List (List Access)}
    (entry : CallEntry initial) (executed : Completed initial final trace) :
    CallResult initial final trace := by
  obtain ⟨checked, reviewedTrace, replay, outcome⟩ := replay_decode_call entry
  obtain ⟨same, sameTrace⟩ := complete_unique entry replay.1 replay.2 executed.1 executed.2
  exact sameTrace ▸ same ▸ outcome

end Snappy.UncompressBlock.X86_64
