import SnappyProofs.UncompressBlock.ARM64SilentPrimitives
import SnappyProofs.UncompressBlock.ARM64PayloadStep
import SnappyProofs.UncompressBlock.ARM64TransferGuards

namespace Snappy.UncompressBlock.ARM64

open Arm64
open EthLib.Networking.Snappy

structure CopyWork (initial current : State) (consumed : Nat) (produced : ByteArray)
    (offset remaining : Nat) : Prop where
  payload : PayloadPosition initial current consumed produced
  offsetPositive : 0 < offset
  offsetFits : offset ≤ produced.size
  lengthFits : produced.size + remaining ≤ outputSize initial
  remainingWord : current.regs.regs 9#5 = BitVec.ofNat 64 remaining
  sourceWord : current.regs.regs 11#5 = outputBase initial + BitVec.ofNat 64 (produced.size - offset)

private theorem copy_source_advance (wide : Bool) (base : Address) (current : State) :
    let transfer : Transfer := ⟨false, wide⟩
    (transfer.afterRepeat base (transfer.after current)).regs.regs 11#5 =
      current.regs.regs 11#5 + BitVec.ofNat 64 transfer.size.bytes := by
  cases wide <;>
    simp [Transfer.afterRepeat, Transfer.afterDecrement, Transfer.after, Transfer.afterLoad,
      Transfer.sourceAddress, Transfer.source, Transfer.temporary, Transfer.size, RegFile.write]

private theorem copy_work_step {initial current : State} {consumed offset remaining : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (work : CopyWork initial current consumed produced offset remaining)
    (wide : Bool) (pc : current.pc = initial.pc + BitVec.ofNat 64 (4 * (Transfer.mk false wide).index))
    (offsetLong : (Transfer.mk false wide).size.bytes ≤ offset)
    (remainingLong : (Transfer.mk false wide).size.bytes ≤ remaining) :
    let transfer : Transfer := ⟨false, wide⟩
    let next := transfer.afterRepeat initial.pc (transfer.after current)
    ∃ trace decoded, MetadataRun initial.pc 4 trace [] current next ∧
      copyBytes produced offset transfer.size.bytes = .ok decoded ∧
      CopyWork initial next consumed decoded offset (remaining - transfer.size.bytes) := by
  let transfer : Transfer := ⟨false, wide⟩
  let width := transfer.size.bytes
  change width ≤ offset at offsetLong
  change width ≤ remaining at remainingLong
  have lengthFits := work.lengthFits
  have outputFits : produced.size + width ≤ outputSize initial := by omega
  have source : transfer.sourceAddress current =
      outputBase initial + BitVec.ofNat 64 (produced.size - offset) := work.sourceWord
  have initialized := work.payload.initialized
  have extent : produced.size - offset + offset = produced.size := by
    have h := work.offsetFits
    omega
  have displaced := (can_read_split current.mem (outputBase initial) (produced.size - offset) offset
    (extent.symm ▸ initialized)).2
  have readable : current.mem.canRead (transfer.sourceAddress current) width = true := by
    rw [source]
    have tail : width + (offset - width) = offset := by omega
    exact (can_read_split current.mem _ width (offset - width) (tail.symm ▸ displaced)).1
  obtain ⟨trace, decoded, execution, copied, payload⟩ :=
    replay_copy_payload_step entry work.payload wide offset pc readable outputFits
      work.offsetPositive work.offsetFits offsetLong source
  obtain ⟨other, matchesReference, otherSize⟩ :=
    copyBytes_exact_length produced offset width work.offsetPositive work.offsetFits
  have same := Except.ok.inj (matchesReference.symm.trans copied)
  have decodedSize : decoded.size = produced.size + width := same ▸ otherSize
  have registers := transfer.advance_registers initial.pc current
  dsimp only at registers
  obtain ⟨_, _, length⟩ := registers
  have width64 : width < 2 ^ 64 := by
    have bound := entry.outputExtent
    omega
  refine ⟨trace, decoded, execution, copied, ⟨payload, work.offsetPositive, ?_, ?_, ?_, ?_⟩⟩
  · have old := work.offsetFits
    omega
  · change decoded.size + (remaining - width) ≤ outputSize initial
    omega
  · rw [length, work.remainingWord, BitVec.ofNat_sub_ofNat_of_le _ _ width64 remainingLong]
  · have old := work.offsetFits
    have shifted : decoded.size - offset = produced.size - offset + width := by omega
    rw [copy_source_advance, work.sourceWord, shifted, BitVec.ofNat_add, BitVec.add_assoc]

private theorem remain_nonzero {initial current : State} {consumed offset remaining : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (work : CopyWork initial current consumed produced offset remaining)
    (positive : 0 < remaining) : current.regs.regs 9#5 ≠ 0#64 := by
  have fit : remaining < 2 ^ 64 := by
    have output := entry.outputExtent
    have count := work.lengthFits
    omega
  rw [work.remainingWord]
  intro zero
  have result := congrArg BitVec.toNat zero
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at result
  omega

/-- Replay the complete byte copy loop. Every copied byte has an initialized
source and contributes exactly the next byte of the pinned EthLib result. -/
theorem replay_complete_byte_copy {initial : State} (entry : CallEntry initial)
    (remaining : Nat) {current : State} {consumed offset : Nat} {produced : ByteArray}
    (work : CopyWork initial current consumed produced offset remaining)
    (pc : current.pc = initial.pc + BitVec.ofNat 64 (4 * byteGuardIndex false)) :
    ∃ final steps trace decoded, MetadataRun initial.pc steps trace [] current final ∧
      steps ≤ 5 * remaining + 1 ∧ final.pc = initial.pc + 20 ∧
      copyBytes produced offset remaining = .ok decoded ∧ PayloadPosition initial final consumed decoded := by
  induction remaining generalizing current produced with
  | zero =>
    have loaded := loaded_outside_output entry work.payload.outside
    obtain ⟨trace, executed⟩ := replay_byte_silent false work.payload.running loaded pc
    let final := afterByteGuard false initial.pc current
    have link : final.pc = initial.pc + 20 := by
      simp [final, afterByteGuard, work.remainingWord]
    exact ⟨final, 1, trace, produced, executed, by decide, link, rfl, work.payload.relocate rfl rfl rfl⟩
  | succ remaining ih =>
    have loaded := loaded_outside_output entry work.payload.outside
    obtain ⟨testTrace, tested⟩ := replay_byte_silent false work.payload.running loaded pc
    let body := afterByteGuard false initial.pc current
    have live : CopyWork initial body consumed produced offset (remaining + 1) :=
      ⟨work.payload.relocate rfl rfl rfl, work.offsetPositive, work.offsetFits,
        work.lengthFits, work.remainingWord, work.sourceWord⟩
    have nonzero := remain_nonzero entry work (by omega)
    have bodyPC : body.pc = initial.pc + BitVec.ofNat 64 (4 * (Transfer.mk false false).index) := by
      simp [body, afterByteGuard, byteGuardIndex, Transfer.index, nonzero]
    have fits : (Transfer.mk false false).size.bytes ≤ offset := work.offsetPositive
    obtain ⟨byteTrace, nextOutput, moved, firstByte, nextWork⟩ :=
      copy_work_step entry live false bodyPC fits (by change 1 ≤ remaining + 1; omega)
    let transfer : Transfer := ⟨false, false⟩
    let next := transfer.afterRepeat initial.pc (transfer.after body)
    have nextPC : next.pc = initial.pc + BitVec.ofNat 64 (4 * byteGuardIndex false) := rfl
    have nextReady : CopyWork initial next consumed nextOutput offset remaining := by
      change CopyWork initial next consumed nextOutput offset (remaining + 1 - 1) at nextWork
      simpa only [Nat.add_sub_cancel] using nextWork
    obtain ⟨final, steps, restTrace, decoded, replay, bounded, nextTag, restBytes, finalPayload⟩ :=
      ih nextReady nextPC
    change copyBytes produced offset 1 = .ok nextOutput at firstByte
    have exactCopy : copyBytes produced offset (remaining + 1) = .ok decoded := by
      rw [Nat.add_comm remaining 1, copyBytes_split, firstByte]
      exact restBytes
    exact ⟨final, (1 + 4) + steps, (testTrace ++ byteTrace) ++ restTrace,
      decoded, (tested.append moved).append replay, by omega, nextTag, exactCopy, finalPayload⟩


/-- The wide copy loop delegates a short tail to the byte loop. Its caller
has established that each eight-byte read stays within the initialized
outgoing prefix. The result is the pinned decoder's full copy. -/
theorem replay_complete_wide_copy {initial : State} (entry : CallEntry initial)
    (remaining : Nat) {current : State} {consumed offset : Nat} {produced : ByteArray}
    (work : CopyWork initial current consumed produced offset remaining) (offsetLong : 8 ≤ offset)
    (pc : current.pc = initial.pc + BitVec.ofNat 64 (4 * qwordGuardIndex false)) :
    ∃ final steps trace decoded, MetadataRun initial.pc steps trace [] current final ∧
      steps ≤ 6 * remaining + 3 ∧ final.pc = initial.pc + 20 ∧
      copyBytes produced offset remaining = .ok decoded ∧ PayloadPosition initial final consumed decoded := by
  induction remaining using Nat.strongRecOn generalizing current produced with
  | ind remaining ih =>
    have loaded := loaded_outside_output entry work.payload.outside
    obtain ⟨testTrace, tested⟩ := replay_qword_silent false work.payload.running loaded pc
    let body := afterQwordGuard false initial.pc current
    have live : CopyWork initial body consumed produced offset remaining :=
      ⟨work.payload.relocate rfl rfl rfl, work.offsetPositive, work.offsetFits,
        work.lengthFits, work.remainingWord, work.sourceWord⟩
    have fits : remaining < 2 ^ 64 := by
      have output := entry.outputExtent
      have count := work.lengthFits
      omega
    have countWord : (current.regs.regs 9#5).toNat = remaining := by
      rw [work.remainingWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    by_cases short : remaining < 8
    · have tailPC : body.pc = initial.pc + BitVec.ofNat 64 (4 * byteGuardIndex false) := by
        simp [body, afterQwordGuard, countWord, short]
      obtain ⟨final, steps, trace, decoded, replay, bound, nextTag, matchesReference, result⟩ :=
        replay_complete_byte_copy entry remaining live tailPC
      exact ⟨final, 2 + steps, testTrace ++ trace, decoded, tested.append replay, by omega,
        nextTag, matchesReference, result⟩
    · have copyPC : body.pc = initial.pc + BitVec.ofNat 64 (4 * (Transfer.mk false true).index) := by
        simp [body, afterQwordGuard, countWord, short, qwordGuardIndex, Transfer.index]
      have countFits : (Transfer.mk false true).size.bytes ≤ remaining := by
        change 8 ≤ remaining
        omega
      obtain ⟨moveTrace, nextOutput, moved, firstBytes, nextWork⟩ :=
        copy_work_step entry live true copyPC offsetLong countFits
      let transfer : Transfer := ⟨false, true⟩
      let next := transfer.afterRepeat initial.pc (transfer.after body)
      have nextPC : next.pc = initial.pc + BitVec.ofNat 64 (4 * qwordGuardIndex false) := rfl
      have nextReady : CopyWork initial next consumed nextOutput offset (remaining - 8) := nextWork
      obtain ⟨final, steps, restTrace, decoded, replay, bounded, nextTag, restBytes, result⟩ :=
        ih (remaining - 8) (by omega) nextReady nextPC
      change copyBytes produced offset 8 = .ok nextOutput at firstBytes
      have exactCopy : copyBytes produced offset remaining = .ok decoded := by
        have parts : remaining = 8 + (remaining - 8) := by omega
        rw [show copyBytes produced offset remaining = copyBytes produced offset (8 + (remaining - 8)) from
          congrArg (copyBytes produced offset) parts, copyBytes_split, firstBytes]
        exact restBytes
      exact ⟨final, (2 + 4) + steps, (testTrace ++ moveTrace) ++ restTrace, decoded,
        (tested.append moved).append replay, by omega, nextTag, exactCopy, result⟩

end Snappy.UncompressBlock.ARM64
