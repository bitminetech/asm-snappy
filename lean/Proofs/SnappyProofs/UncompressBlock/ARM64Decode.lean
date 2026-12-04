import SnappyProofs.UncompressBlock.ARM64SourceMetadata
import SnappyProofs.UncompressBlock.ARM64Empty

namespace Snappy.UncompressBlock.ARM64

open Arm64

def ResultLayout (initial final : State) : Prop :=
  final.regs.regs 4#5 = outputBase initial ∧
    final.regs.regs 5#5 = outputBase initial + BitVec.ofNat 64 (outputSize initial)

def decodeCompletion (initial final : State) (decoded : Option ByteArray) : Prop :=
  final.pc = final.readReg64 (.gpr 30) ∧ final.status = .Running ∧
  CellsUnchangedOutsideOutput initial final ∧ PermissionsUnchanged initial final ∧
  match decoded with
  | some out =>
    if out.size = outputSize initial then
      final.readReg64 (.gpr 0) = 0 ∧ ByteView final.mem (outputBase initial) out ∧
        final.mem.canRead (outputBase initial) out.size = true ∧ ResultLayout initial final
    else
      final.readReg64 (.gpr 0) = 2
  | none => final.readReg64 (.gpr 0) = 2

private theorem replay_decoder_end {initial current : State} {consumed fuel : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (loop : LoopEntry initial current consumed produced)
    (permissions : PermissionsUnchanged initial current) (exhausted : consumed = sourceSize initial) :
    ∃ final trace, MetadataRun initial.pc 6 trace [] current final ∧
      decodeCompletion initial final (decodeSuffix initial consumed produced fuel) := by
  obtain ⟨final, trace, ran, status, memory, _, pc, running, link, layoutBase, layoutEnd⟩ :=
    replay_finish_loop entry loop exhausted
  refine ⟨final, trace, ran, pc.trans link.symm, running, ?_, ?_, ?_⟩
  · intro address outside
    rw [memory]
    exact loop.outside address outside
  · intro address
    rw [memory]
    exact permissions address
  · rw [decodeSuffix_end exhausted]
    change if produced.size = outputSize initial then
      final.readReg64 (.gpr 0) = 0 ∧ ByteView final.mem (outputBase initial) produced ∧
        final.mem.canRead (outputBase initial) produced.size = true ∧ ResultLayout initial final
      else final.readReg64 (.gpr 0) = 2
    by_cases full : produced.size = outputSize initial
    · rw [ite_eq_left full]
      exact ⟨by simpa [full] using status, memory.symm ▸ loop.outputPrefix,
        memory.symm ▸ loop.initializedReadable, layoutBase.trans loop.outputStart, layoutEnd.trans loop.outputEnd⟩
    · simpa [full] using status

private theorem add_step_budget {budget steps more fuel : Nat}
    (first : steps ≤ budget) (rest : more ≤ budget * fuel + 6) :
    steps + more ≤ budget * (fuel + 1) + 6 := by
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- The live decoder either consumes a tag and strictly advances the input,
or returns. Its semantic instruction count is bounded solely by Span sizes. -/
theorem replay_decode_loop {initial current : State} {consumed fuel : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (loop : LoopEntry initial current consumed produced)
    (permissions : PermissionsUnchanged initial current)
    (enough : sourceSize initial - consumed ≤ fuel) :
    ∃ final steps trace, MetadataRun initial.pc steps trace
      (decodeWords initial consumed produced.size fuel) current final ∧
      steps ≤ (6 * outputSize initial + 500) * fuel + 6 ∧
      decodeCompletion initial final (decodeSuffix initial consumed produced fuel) := by
  induction fuel generalizing current consumed produced with
  | zero =>
    have exhausted : consumed = sourceSize initial := by have := loop.sourceBound; omega
    obtain ⟨final, trace, ran, result⟩ := replay_decoder_end (fuel := 0) entry loop permissions exhausted
    exact ⟨final, 6, trace, (decodeWords_end exhausted).symm ▸ ran, by simp, result⟩
  | succ fuel ih =>
    by_cases exhausted : consumed = sourceSize initial
    · obtain ⟨final, trace, ran, result⟩ :=
        replay_decoder_end (fuel := fuel + 1) entry loop permissions exhausted
      exact ⟨final, 6, trace, (decodeWords_end exhausted).symm ▸ ran, by omega, result⟩
    · have available : consumed < sourceSize initial := by have := loop.sourceBound; omega
      obtain ⟨next, steps, trace, ran, bound, post⟩ := replay_element entry loop permissions available
      rw [decodeSuffix_cons available, decodeWords_cons available]
      cases action : elementAction initial consumed produced with
      | none =>
        rw [action] at post
        rcases post with ⟨status, pc, outside, samePermissions, running⟩
        have stepBound : steps ≤ (6 * outputSize initial + 500) * (fuel + 1) + 6 := by
          exact add_step_budget bound (show 0 ≤ _ by omega)
        refine ⟨next, steps, trace, ?_, stepBound, pc, running, outside, samePermissions, status⟩
        simpa only [Option.map_none, Option.getD_none, List.append_nil] using ran
      | some elem =>
        rcases elem with ⟨consumedNext, outputNext⟩
        rw [action] at post
        obtain ⟨advanced, loopNext, nextPermissions⟩ := post
        have fuelNext : sourceSize initial - consumedNext ≤ fuel := by omega
        obtain ⟨final, moreSteps, moreTrace, more, moreBound, result⟩ := ih loopNext nextPermissions fuelNext
        have total := add_step_budget bound moreBound
        refine ⟨final, steps + moreSteps, trace ++ moreTrace, ?_, total, result⟩
        simpa only [Option.map_some, Option.getD_some] using ran.append more

def returnedReference (initial final : State) : Prop :=
  final.pc = final.readReg64 (.gpr 30) ∧ final.status = .Running ∧
  CellsUnchangedOutsideOutput initial final ∧ PermissionsUnchanged initial final ∧
  match reference initial with
  | .ok out =>
    final.readReg64 (.gpr 0) = 0 ∧ ByteView final.mem (outputBase initial) out ∧
      final.mem.canRead (outputBase initial) out.size = true ∧ ResultLayout initial final
  | .error _ => final.readReg64 (.gpr 0) = 2

private theorem completion_reference {initial final : State}
    (completed : decodeCompletion initial final (decodeSuffix initial 0 ByteArray.empty (sourceSize initial))) :
    returnedReference initial final := by
  have size : (sourceBytes initial).length = sourceSize initial := by simp [sourceBytes]
  unfold decodeSuffix at completed
  simp only [List.drop_zero] at completed
  unfold returnedReference reference SnappyReference.uncompressBlock
  rw [size]
  cases decoded : EthLib.Networking.Snappy.decompressElements (outputSize initial) (sourceBytes initial)
      ByteArray.empty (sourceSize initial) with
  | error err => simpa [decoded, decodeCompletion, Except.mapError, Except.toOption, bind, Except.bind] using completed
  | ok output =>
    by_cases full : output.size = outputSize initial <;>
      simpa [decoded, decodeCompletion, Except.mapError, Except.toOption, bind, Except.bind, full] using completed

/-- Live entry-to-return execution agrees with the pinned Snappy reference.
The corrupted ordinary destination may contain a partial output. -/
theorem replay_decode_call_metadata {initial : State} (entry : CallEntry initial) :
    ∃ final steps trace, MetadataRun initial.pc steps trace
      (spanWords initial ++ (publicEncoding initial).flatMap HeaderObservation.words) initial final ∧
      steps ≤ (6 * outputSize initial + 500) * sourceSize initial + 11 ∧ returnedReference initial final := by
  obtain ⟨startTrace, prelude⟩ := replay_prelude_metadata entry
  have position := prelude_initializes_loop entry
  have memory : (evalPrelude initial).mem = initial.mem := (prelude_values entry).2.2.1
  have permissions : PermissionsUnchanged initial (evalPrelude initial) := by intro address; rw [memory]
  obtain ⟨final, steps, trace, ran, bound, result⟩ :=
    replay_decode_loop (fuel := sourceSize initial) entry position permissions (by omega)
  refine ⟨final, 5 + steps, startTrace ++ trace, ?_, by omega, completion_reference result⟩
  simpa [initial_words_from_publicEncoding] using prelude.append ran

theorem replay_decode_call {initial : State} (entry : CallEntry initial) :
    ∃ final steps trace, TracedSteps initial.pc steps trace initial final ∧
      steps ≤ (6 * outputSize initial + 500) * sourceSize initial + 11 ∧ returnedReference initial final := by
  obtain ⟨final, steps, trace, ran, bound, post⟩ := replay_decode_call_metadata entry
  exact ⟨final, steps, trace, ran.traced, bound, post⟩

end Snappy.UncompressBlock.ARM64
