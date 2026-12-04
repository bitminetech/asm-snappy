import SnappyProofs.UncompressBlock.ARM64Silent
import SnappyProofs.UncompressBlock.ARM64Permissions

namespace Snappy.UncompressBlock.ARM64

open Arm64
open EthLib.Networking.Snappy

/-- The invariant through the data-transfer loops. Uninitialized output bytes
carry no reference values and have not been granted to the copy reader. -/
structure PayloadPosition (initial current : State) (consumed : Nat) (produced : ByteArray) : Prop where
  cursors : Cursors initial current consumed produced.size
  output : ByteView current.mem (outputBase initial) produced
  initialized : current.mem.canRead (outputBase initial) produced.size = true
  permissions : PermissionsUnchanged initial current
  outside : CellsUnchangedOutsideOutput initial current
  running : current.status = .Running
  sourceEnd : current.regs.regs 3#5 = sourceBase initial + BitVec.ofNat 64 (sourceSize initial)
  outputStart : current.regs.regs 4#5 = outputBase initial
  outputEnd : current.regs.regs 5#5 = outputBase initial + BitVec.ofNat 64 (outputSize initial)

theorem PayloadPosition.relocate {initial current next : State} {consumed : Nat} {produced : ByteArray}
    (position : PayloadPosition initial current consumed produced)
    (registers : next.regs = current.regs) (memory : next.mem = current.mem)
    (status : next.status = current.status) : PayloadPosition initial next consumed produced := by
  refine ⟨⟨?_, ?_, position.cursors.sourceWithin, position.cursors.outputWithin⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [registers]
    exact position.cursors.source
  · rw [registers]
    exact position.cursors.output
  · rw [memory]
    exact position.output
  · rw [memory]
    exact position.initialized
  · intro address
    rw [memory]
    exact position.permissions address
  · intro address outside
    rw [memory]
    exact position.outside address outside
  · rw [status]
    exact position.running
  · rw [registers]
    exact position.sourceEnd
  · rw [registers]
    exact position.outputStart
  · rw [registers]
    exact position.outputEnd

theorem Transfer.keeps_reg (transfer : Transfer) (base : Address) (current : State) (index : BitVec 5)
    (source : index ≠ 2#5) (dest : index ≠ 6#5) (length : index ≠ 9#5)
    (copySource : index ≠ 11#5) (byte : index ≠ 12#5) :
    (transfer.afterRepeat base (transfer.after current)).regs.regs index = current.regs.regs index := by
  rcases transfer with ⟨literal, wide⟩
  cases literal <;> cases wide <;>
    simp [Transfer.afterRepeat, Transfer.afterDecrement, Transfer.after, Transfer.afterLoad,
      Transfer.sourceAddress, Transfer.source, Transfer.temporary, Transfer.size, RegFile.write,
      source, dest, length, copySource, byte]

private theorem replay_payload_transfer {initial current : State} {consumed : Nat}
    {produced nextOutput : ByteArray} (entry : CallEntry initial)
    (position : PayloadPosition initial current consumed produced) (transfer : Transfer)
    (pc : current.pc = initial.pc + BitVec.ofNat 64 (4 * transfer.index))
    (readable : current.mem.canRead (transfer.sourceAddress current) transfer.size.bytes = true)
    (sourceFits : consumed + transfer.inputBytes ≤ sourceSize initial)
    (outputFits : produced.size + transfer.size.bytes ≤ outputSize initial)
    (nextSize : nextOutput.size = produced.size + transfer.size.bytes)
    (nextView : ByteView (transfer.after current).mem (outputBase initial) nextOutput) :
    let next := transfer.afterRepeat initial.pc (transfer.after current)
    ∃ trace, MetadataRun initial.pc 4 trace [] current next ∧
      PayloadPosition initial next (consumed + transfer.inputBytes) nextOutput := by
  have cursor : outputCursor current = outputBase initial + BitVec.ofNat 64 produced.size :=
    position.cursors.output
  have writable : current.mem.canWrite (outputCursor current) transfer.size.bytes = true := by
    rw [cursor]
    exact output_window_writable entry position.permissions outputFits
  have coordinates (lane : Nat) (inside : lane < transfer.size.bytes) :
      OutputByte initial (outputCursor current + BitVec.ofNat 64 lane) := by
    refine ⟨produced.size + lane, by omega, ?_⟩
    rw [cursor, BitVec.ofNat_add, BitVec.add_assoc]
  obtain ⟨trace, replay, outside⟩ :=
    replay_transfer_iteration entry transfer position.running pc readable writable position.outside coordinates
  have taped := replay.silent position.running
    (by rcases transfer with ⟨literal, wide⟩; cases literal <;> cases wide <;> decide) pc
    (by rcases transfer with ⟨literal, wide⟩; cases literal <;> cases wide <;> decide)
  have advanced := transfer.advance_cursors position.cursors sourceFits outputFits
  have initialized := transfer.extends_initialized entry position.permissions produced.size
    position.initialized cursor outputFits
  refine ⟨trace, taped, ⟨nextSize.symm ▸ advanced, nextView, nextSize.symm ▸ initialized,
    transfer.preserve_permissions position.permissions, outside, position.running, ?_, ?_, ?_⟩⟩
  · rw [transfer.keeps_reg _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact position.sourceEnd
  · rw [transfer.keeps_reg _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact position.outputStart
  · rw [transfer.keeps_reg _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact position.outputEnd

/-- An actual literal iteration appends a chunk from its source span and keeps
the permissions and untouched memory needed for the next iteration. -/
theorem replay_literal_payload_step {initial current : State} {consumed : Nat}
    {produced chunk : ByteArray} (entry : CallEntry initial)
    (position : PayloadPosition initial current consumed produced) (wide : Bool)
    (pc : current.pc = initial.pc + BitVec.ofNat 64 (4 * (Transfer.mk true wide).index))
    (readable : current.mem.canRead ((Transfer.mk true wide).sourceAddress current)
      (Transfer.mk true wide).size.bytes = true)
    (sourceFits : consumed + (Transfer.mk true wide).inputBytes ≤ sourceSize initial)
    (outputFits : produced.size + (Transfer.mk true wide).size.bytes ≤ outputSize initial)
    (bytes : ByteView current.mem ((Transfer.mk true wide).sourceAddress current) chunk)
    (width : chunk.size = (Transfer.mk true wide).size.bytes) :
    let transfer : Transfer := ⟨true, wide⟩
    let next := transfer.afterRepeat initial.pc (transfer.after current)
    ∃ trace, MetadataRun initial.pc 4 trace [] current next ∧
      PayloadPosition initial next (consumed + transfer.inputBytes) (produced ++ chunk) := by
  let transfer : Transfer := ⟨true, wide⟩
  have bounded : produced.size + chunk.size ≤ 2 ^ 64 := by
    have extent := entry.outputExtent
    rw [width]
    omega
  have written := transfer.appends_bytes current (outputBase initial) produced chunk position.output
    bytes width position.cursors.output bounded
  exact replay_payload_transfer entry position transfer pc readable sourceFits outputFits
    (by rw [ByteArray.size_append, width]) written

/-- An actual backward-reference iteration agrees with the corresponding
prefix of EthLib's copy. In the wide path the transfer width is at most the
offset, so the read never reaches the bytes this iteration is about to write. -/
theorem replay_copy_payload_step {initial current : State} {consumed : Nat}
    {produced : ByteArray} (entry : CallEntry initial)
    (position : PayloadPosition initial current consumed produced) (wide : Bool) (offset : Nat)
    (pc : current.pc = initial.pc + BitVec.ofNat 64 (4 * (Transfer.mk false wide).index))
    (readable : current.mem.canRead ((Transfer.mk false wide).sourceAddress current)
      (Transfer.mk false wide).size.bytes = true)
    (outputFits : produced.size + (Transfer.mk false wide).size.bytes ≤ outputSize initial)
    (positive : 0 < offset) (offsetFits : offset ≤ produced.size)
    (widthFits : (Transfer.mk false wide).size.bytes ≤ offset)
    (source : (Transfer.mk false wide).sourceAddress current =
      outputBase initial + BitVec.ofNat 64 (produced.size - offset)) :
    let transfer : Transfer := ⟨false, wide⟩
    let next := transfer.afterRepeat initial.pc (transfer.after current)
    ∃ trace decoded, MetadataRun initial.pc 4 trace [] current next ∧
      copyBytes produced offset transfer.size.bytes = .ok decoded ∧
      PayloadPosition initial next consumed decoded := by
  let transfer : Transfer := ⟨false, wide⟩
  have bounded : produced.size + transfer.size.bytes ≤ 2 ^ 64 := by
    change produced.size + transfer.size.bytes ≤ outputSize initial at outputFits
    have extent := entry.outputExtent
    omega
  obtain ⟨decoded, agrees, written⟩ := transfer.copy_matches_ethlib current (outputBase initial)
    produced offset position.output positive offsetFits widthFits position.cursors.output source bounded
  obtain ⟨other, referenceCopy, size⟩ :=
    copyBytes_exact_length produced offset transfer.size.bytes positive offsetFits
  have same := Except.ok.inj (referenceCopy.symm.trans agrees)
  have decodedSize := same ▸ size
  have sourceFits : consumed + transfer.inputBytes ≤ sourceSize initial := position.cursors.sourceWithin
  obtain ⟨trace, executed, updated⟩ :=
    replay_payload_transfer entry position transfer pc readable sourceFits outputFits decodedSize written
  exact ⟨trace, decoded, executed, agrees, updated⟩

end Snappy.UncompressBlock.ARM64
