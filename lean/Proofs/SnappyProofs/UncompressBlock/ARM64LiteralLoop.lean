import SnappyProofs.UncompressBlock.ARM64SilentPrimitives
import SnappyProofs.UncompressBlock.ARM64PayloadStep
import SnappyProofs.UncompressBlock.ARM64TransferGuards

namespace Snappy.UncompressBlock.ARM64

open Arm64

structure LiteralWork (initial current : State) (consumed : Nat) (produced pending : ByteArray) : Prop where
  payload : PayloadPosition initial current consumed produced
  sourceFits : consumed + pending.size ≤ sourceSize initial
  outputFits : produced.size + pending.size ≤ outputSize initial
  remainingWord : current.regs.regs 9#5 = BitVec.ofNat 64 pending.size
  remainingBytes : ByteView current.mem (sourceBase initial + BitVec.ofNat 64 consumed) pending

def literalHead (pending : ByteArray) (width : Nat) : ByteArray := pending.extract 0 width
def literalTail (pending : ByteArray) (width : Nat) : ByteArray := pending.extract width pending.size

theorem literal_head_size (pending : ByteArray) (width : Nat) (fits : width ≤ pending.size) :
    (literalHead pending width).size = width := by
  simp [literalHead, ByteArray.size_extract, Nat.min_eq_left fits]

theorem literal_tail_size (pending : ByteArray) (width : Nat) :
    (literalTail pending width).size = pending.size - width := by
  simp [literalTail, ByteArray.size_extract]

theorem literal_parts (pending : ByteArray) (width : Nat) (fits : width ≤ pending.size) :
    pending = literalHead pending width ++ literalTail pending width := by
  simpa only [literalHead, literalTail, ByteArray.extract_zero_size] using
    (ByteArray.extract_eq_extract_append_extract (a := pending) (i := 0) (k := pending.size)
      width (by omega) fits)

/-- One literal iteration uses the guarded head of the remaining bytes,
writes it verbatim, and keeps the untouched source tail available. -/
theorem literal_work_step {initial current : State} {consumed : Nat} {produced pending : ByteArray}
    (entry : CallEntry initial) (work : LiteralWork initial current consumed produced pending)
    (wide : Bool) (pc : current.pc = initial.pc + BitVec.ofNat 64 (4 * (Transfer.mk true wide).index))
    (countFits : (Transfer.mk true wide).size.bytes ≤ pending.size) :
    let transfer : Transfer := ⟨true, wide⟩
    let width := transfer.size.bytes
    let next := transfer.afterRepeat initial.pc (transfer.after current)
    ∃ trace, MetadataRun initial.pc 4 trace [] current next ∧
      LiteralWork initial next (consumed + width) (produced ++ literalHead pending width)
        (literalTail pending width) := by
  let transfer : Transfer := ⟨true, wide⟩
  let width := transfer.size.bytes
  let head := literalHead pending width
  let tail := literalTail pending width
  change width ≤ pending.size at countFits
  have sourceFits := work.sourceFits
  have outputFits := work.outputFits
  have headSize := literal_head_size pending width countFits
  have tailSize := literal_tail_size pending width
  have source : transfer.sourceAddress current = sourceBase initial + BitVec.ofNat 64 consumed :=
    work.payload.cursors.source
  have readable : current.mem.canRead (transfer.sourceAddress current) width = true := by
    rw [source]
    exact source_range_readable entry work.payload.outside (by omega)
  have headView : ByteView current.mem (transfer.sourceAddress current) head := by
    intro index inside
    rw [source]
    have original : index < pending.size := by change index < (literalHead pending width).size at inside; omega
    rw [work.remainingBytes index original]
    change index < (pending.extract 0 width).size at inside
    change (pending[index]'original).toBitVec =
      ((pending.extract 0 width)[index]'inside).toBitVec
    simp only [ByteArray.getElem_extract, Nat.zero_add]
  have inExtent : consumed + transfer.inputBytes ≤ sourceSize initial := by
    change consumed + width ≤ sourceSize initial
    omega
  have outExtent : produced.size + width ≤ outputSize initial := by omega
  obtain ⟨trace, replay, payload⟩ := replay_literal_payload_step entry work.payload wide pc
    readable inExtent outExtent headView headSize
  let next := transfer.afterRepeat initial.pc (transfer.after current)
  have registers := transfer.advance_registers initial.pc current
  dsimp only at registers
  obtain ⟨_, _, count⟩ := registers
  have width64 : width < 2 ^ 64 := by
    have bound := entry.outputExtent
    omega
  refine ⟨trace, replay, ⟨payload, ?_, ?_, ?_, ?_⟩⟩
  · change consumed + width + tail.size ≤ sourceSize initial
    change tail.size = pending.size - width at tailSize
    omega
  · change (produced ++ head).size + tail.size ≤ outputSize initial
    rw [ByteArray.size_append]
    change head.size = width at headSize
    change tail.size = pending.size - width at tailSize
    omega
  · rw [count, work.remainingWord, BitVec.ofNat_sub_ofNat_of_le _ _ width64 countFits, ← tailSize]
  · intro index inside
    change index < tail.size at inside
    change tail.size = pending.size - width at tailSize
    have oldIndex : width + index < pending.size := by omega
    have original : consumed + width + index < sourceSize initial := by omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [source_byte_preserved entry payload.outside _ original]
    rw [← source_byte_preserved entry work.payload.outside _ original]
    rw [Nat.add_assoc, BitVec.ofNat_add, ← BitVec.add_assoc]
    rw [work.remainingBytes _ oldIndex]
    change index < (pending.extract width pending.size).size at inside
    change (pending[width + index]'oldIndex).toBitVec =
      ((pending.extract width pending.size)[index]'inside).toBitVec
    rw [ByteArray.getElem_extract]


private theorem literalWorkRelocate {initial current next : State} {consumed : Nat}
    {produced pending : ByteArray} (work : LiteralWork initial current consumed produced pending)
    (registers : next.regs = current.regs) (memory : next.mem = current.mem)
    (status : next.status = current.status) :
    LiteralWork initial next consumed produced pending := by
  refine ⟨work.payload.relocate registers memory status, work.sourceFits, work.outputFits, ?_, ?_⟩
  · rw [registers]
    exact work.remainingWord
  · rw [memory]
    exact work.remainingBytes

private theorem literal_count {initial current : State} {consumed : Nat} {produced pending : ByteArray}
    (entry : CallEntry initial) (work : LiteralWork initial current consumed produced pending) :
    (current.regs.regs 9#5).toNat = pending.size := by
  have small : pending.size < 2 ^ 64 := by
    have output := entry.outputExtent
    have capacity := work.outputFits
    omega
  rw [work.remainingWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

private theorem literal_join {initial final : State} {consumed width : Nat} {produced pending : ByteArray}
    (fits : width ≤ pending.size)
    (tail : PayloadPosition initial final (consumed + width + (literalTail pending width).size)
      ((produced ++ literalHead pending width) ++ literalTail pending width)) :
    PayloadPosition initial final (consumed + pending.size) (produced ++ pending) := by
  have lengths : width + (literalTail pending width).size = pending.size := by
    rw [literal_tail_size]
    omega
  rw [Nat.add_assoc, lengths, ByteArray.append_assoc, ← literal_parts pending width fits] at tail
  exact tail

private def literalDoneJump : Instr := .b (-160)

private theorem literal_done_decode : decoded 45 = some literalDoneJump := by
  decide +kernel

private theorem literal_done_effect (base : Address) (state : State) (pc : state.pc = base + 180#64) :
    (program base).evalInst literalDoneJump state = { state with pc := base + 20#64 } := by
  simp [Program.evalInst, execInstWithSvc, literalDoneJump, State.setPC, pc, BitVec.add_assoc]

/-- The byte literal loop copies the whole pending source slice into the
initialized output and returns to the next tag. -/
theorem replay_complete_byte_literal {initial : State} (entry : CallEntry initial)
    (remaining : Nat) {current : State} {consumed : Nat} {produced pending : ByteArray}
    (count : pending.size = remaining) (work : LiteralWork initial current consumed produced pending)
    (pc : current.pc = initial.pc + BitVec.ofNat 64 (4 * byteGuardIndex true)) :
    ∃ final steps trace, MetadataRun initial.pc steps trace [] current final ∧
      steps ≤ 5 * remaining + 2 ∧ final.pc = initial.pc + 20 ∧
      PayloadPosition initial final (consumed + pending.size) (produced ++ pending) := by
  induction remaining generalizing current consumed produced pending with
  | zero =>
    have empty : pending = ByteArray.empty := ByteArray.size_eq_zero_iff.mp count
    subst pending
    have loaded := loaded_outside_output entry work.payload.outside
    obtain ⟨testTrace, tested⟩ := replay_byte_silent true work.payload.running loaded pc
    let advanced := afterByteGuard true initial.pc current
    have advancePC : advanced.pc = initial.pc + 180#64 := by
      simp [advanced, afterByteGuard, work.remainingWord]
    have advanceLive : advanced.status = .Running := work.payload.running
    have advanceLoaded : ImageLoaded initial.pc advanced.mem := loaded
    have returned := MetadataRun.singleSilent (by decide : 45 < 95) literal_done_decode
      advanceLive advanceLoaded advancePC (by decide)
    rw [literal_done_effect initial.pc advanced advancePC] at returned
    let final := { advanced with pc := initial.pc + 20#64 }
    have result : PayloadPosition initial final consumed produced :=
      work.payload.relocate rfl rfl rfl
    exact ⟨final, 2, _, tested.append returned, by decide, rfl,
      by simpa only [ByteArray.size_empty, Nat.add_zero, ByteArray.append_empty] using result⟩
  | succ remaining ih =>
    have loaded := loaded_outside_output entry work.payload.outside
    obtain ⟨testTrace, tested⟩ := replay_byte_silent true work.payload.running loaded pc
    let body := afterByteGuard true initial.pc current
    have ready := literalWorkRelocate work (next := body) rfl rfl rfl
    have nonzero : current.regs.regs 9#5 ≠ 0#64 := by
      intro zero
      have h := literal_count entry work
      rw [zero, count] at h
      change 0 = remaining + 1 at h
      omega
    have bodyPC : body.pc = initial.pc + BitVec.ofNat 64 (4 * (Transfer.mk true false).index) := by
      simp [body, afterByteGuard, byteGuardIndex, Transfer.index, nonzero]
    have size : 1 ≤ pending.size := by omega
    obtain ⟨dataTrace, moved, nextWork⟩ := literal_work_step entry ready false bodyPC size
    let transfer : Transfer := ⟨true, false⟩
    let next := transfer.afterRepeat initial.pc (transfer.after body)
    have nextPC : next.pc = initial.pc + BitVec.ofNat 64 (4 * byteGuardIndex true) := rfl
    have tailSize : (literalTail pending 1).size = remaining := by
      rw [literal_tail_size, count]
      omega
    obtain ⟨final, steps, restTrace, replay, bound, tagPC, output⟩ := ih tailSize nextWork nextPC
    exact ⟨final, (1 + 4) + steps, (testTrace ++ dataTrace) ++ restTrace,
      (tested.append moved).append replay, by omega, tagPC, literal_join size output⟩

/-- The wide literal loop transfers eight-byte heads until the byte loop can
copy the tail. Its output is the literal's entire source slice. -/
theorem replay_complete_wide_literal {initial : State} (entry : CallEntry initial)
    (remaining : Nat) {current : State} {consumed : Nat} {produced pending : ByteArray}
    (count : pending.size = remaining) (work : LiteralWork initial current consumed produced pending)
    (pc : current.pc = initial.pc + BitVec.ofNat 64 (4 * qwordGuardIndex true)) :
    ∃ final steps trace, MetadataRun initial.pc steps trace [] current final ∧
      steps ≤ 6 * remaining + 4 ∧ final.pc = initial.pc + 20 ∧
      PayloadPosition initial final (consumed + pending.size) (produced ++ pending) := by
  induction remaining using Nat.strongRecOn generalizing current consumed produced pending with
  | ind remaining ih =>
    have loaded := loaded_outside_output entry work.payload.outside
    obtain ⟨testTrace, tested⟩ := replay_qword_silent true work.payload.running loaded pc
    let body := afterQwordGuard true initial.pc current
    have ready := literalWorkRelocate work (next := body) rfl rfl rfl
    have countWord := (literal_count entry work).trans count
    by_cases short : remaining < 8
    · have tailPC : body.pc = initial.pc + BitVec.ofNat 64 (4 * byteGuardIndex true) := by
        simp [body, afterQwordGuard, countWord, short]
      obtain ⟨final, steps, trace, replay, bound, tagPC, output⟩ :=
        replay_complete_byte_literal entry remaining count ready tailPC
      exact ⟨final, 2 + steps, testTrace ++ trace, tested.append replay, by omega, tagPC, output⟩
    · have bodyPC : body.pc = initial.pc + BitVec.ofNat 64 (4 * (Transfer.mk true true).index) := by
        simp [body, afterQwordGuard, countWord, short, qwordGuardIndex, Transfer.index]
      have size : 8 ≤ pending.size := by omega
      obtain ⟨dataTrace, moved, nextWork⟩ := literal_work_step entry ready true bodyPC size
      let transfer : Transfer := ⟨true, true⟩
      let next := transfer.afterRepeat initial.pc (transfer.after body)
      have nextPC : next.pc = initial.pc + BitVec.ofNat 64 (4 * qwordGuardIndex true) := rfl
      have tailSize : (literalTail pending 8).size = remaining - 8 := by
        rw [literal_tail_size, count]
      obtain ⟨final, steps, restTrace, replay, bound, tagPC, output⟩ :=
        ih (remaining - 8) (by omega) tailSize nextWork nextPC
      exact ⟨final, (2 + 4) + steps, (testTrace ++ dataTrace) ++ restTrace,
        (tested.append moved).append replay, by omega, tagPC, literal_join size output⟩

end Snappy.UncompressBlock.ARM64
