import SnappyProofs.UncompressBlock.ARM64Tag
import SnappyProofs.UncompressBlock.ARM64PayloadStep

namespace Snappy.UncompressBlock.ARM64

open Arm64

theorem PayloadPosition.toLoopEntry {initial current : State} {consumed : Nat} {produced : ByteArray}
    (position : PayloadPosition initial current consumed produced)
    (pc : current.pc = initial.pc + 20) : LoopEntry initial current consumed produced :=
  ⟨pc, position.running, position.cursors.sourceWithin, position.cursors.outputWithin,
    position.cursors.source, position.sourceEnd, position.outputStart, position.outputEnd,
    position.cursors.output, position.initialized, position.output, position.outside⟩

theorem LoopEntry.toPayloadPosition {initial current : State} {consumed : Nat} {produced : ByteArray}
    (loop : LoopEntry initial current consumed produced)
    (permissions : PermissionsUnchanged initial current) :
    PayloadPosition initial current consumed produced :=
  ⟨loop.cursors, loop.outputPrefix, loop.initializedReadable, permissions,
    loop.outside, loop.running, loop.sourceEnd, loop.outputStart, loop.outputEnd⟩

theorem PayloadPosition.readonlyAdvance {initial current next : State}
    {consumed nextConsumed : Nat} {produced : ByteArray}
    (position : PayloadPosition initial current consumed produced)
    (sourceWithin : nextConsumed ≤ sourceSize initial)
    (source : next.regs.regs 2#5 = sourceBase initial + BitVec.ofNat 64 nextConsumed)
    (memory : next.mem = current.mem) (running : next.status = .Running)
    (stable : ∀ index : BitVec 5, index = 3 ∨ index = 4 ∨ index = 5 ∨ index = 6 →
      next.regs.regs index = current.regs.regs index) :
    PayloadPosition initial next nextConsumed produced := by
  refine ⟨⟨source, ?_, sourceWithin, position.cursors.outputWithin⟩,
    memory.symm ▸ position.output, memory.symm ▸ position.initialized,
    fun address => ?_, fun address outside => ?_, running, ?_, ?_, ?_⟩
  · rw [stable 6#5 (Or.inr (Or.inr (Or.inr rfl)))]
    exact position.cursors.output
  · rw [memory]
    exact position.permissions address
  · rw [memory]
    exact position.outside address outside
  · rw [stable 3#5 (Or.inl rfl)]
    exact position.sourceEnd
  · rw [stable 4#5 (Or.inr (Or.inl rfl))]
    exact position.outputStart
  · rw [stable 5#5 (Or.inr (Or.inr (Or.inl rfl)))]
    exact position.outputEnd

/-- Enter a literal or copy header with the tag consumed and payload ownership
preserved. The two branches depend solely on the tag's low two bits. -/
theorem replay_element_start {initial current : State} {consumed : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (loop : LoopEntry initial current consumed produced)
    (permissions : PermissionsUnchanged initial current) (available : consumed < sourceSize initial) :
    ∃ next trace, MetadataRun initial.pc 5 trace
      [(initial.mem.read8 (sourceBase initial + BitVec.ofNat 64 consumed)).zeroExtend 64] current next ∧
      PayloadPosition initial next (consumed + 1) produced ∧
      (let tag := initial.mem.read8 (sourceBase initial + BitVec.ofNat 64 consumed)
       next.pc = initial.pc + (if tag.toNat % 4 = 0 then 40#64 else 184#64) ∧
       next.regs.regs 7#5 = tag.zeroExtend 64 ∧
       (next.regs.regs 8#5).toNat = tag.toNat % 4) := by
  obtain ⟨next, trace, replay, values⟩ := replay_next_tag entry loop available
  dsimp only at values
  obtain ⟨pc, source, tag, kind, memory, running, stable⟩ := values
  refine ⟨next, trace, replay, (loop.toPayloadPosition permissions).readonlyAdvance
    (by omega) source memory running ?_, pc, tag, kind⟩
  intro index payloadRegister
  rcases payloadRegister with h | h | h | h <;> subst index <;>
    exact stable _ (by decide) (by decide) (by decide)

end Snappy.UncompressBlock.ARM64
