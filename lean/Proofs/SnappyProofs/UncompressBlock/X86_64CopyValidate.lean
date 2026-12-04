import SnappyProofs.UncompressBlock.X86_64CopySetup
import SnappyProofs.UncompressBlock.X86_64CopyPayload
import SnappyProofs.UncompressBlock.X86_64Element

namespace Snappy.UncompressBlock.X86_64

open X86
open EthLib.Networking.Snappy

def copyOffset (state : Cpu) : Nat := state.regs.rsi.toNat
def copyLength (state : Cpu) : Nat := state.regs.rdi.toNat

theorem replay_copy_validation {initial : CallState} {current : Cpu} {consumed : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (position : Position initial.cpu current consumed produced)
    (pc : current.rip = initial.cpu.rip + 280#64) :
    ∃ final trace, trace.length ≤ 10 ∧ Traced initial.cpu.rip trace current final ∧ ReadFree trace ∧
      Position initial.cpu final consumed produced ∧ final.regs.rdi = current.regs.rdi ∧
      final.regs.rsi = current.regs.rsi ∧
      final.rip = initial.cpu.rip +
        (if copyOffset current = 0 ∨ produced.size < copyOffset current ∨
            outputSize initial.cpu < produced.size + copyLength current then 379#64 else 307#64) := by
  obtain ⟨nonzero, test, testLen, tested, offsetFree, postPC, sameRegs, sameMem, postLive⟩ :=
    replay_offset_check entry (position.image entry) position.running pc
  have postPosition : Position initial.cpu nonzero consumed produced := by
    apply position.relocate sameMem postLive <;> rw [sameRegs]
  have beforeLen : nonzero.regs.rdi = current.regs.rdi := by rw [sameRegs]
  have beforeOffset : nonzero.regs.rsi = current.regs.rsi := by rw [sameRegs]
  have zeroIff : current.regs.rsi = 0#64 ↔ copyOffset current = 0 := by
    unfold copyOffset
    rw [← BitVec.toNat_inj]
    rfl
  by_cases zero : copyOffset current = 0
  · exact ⟨nonzero, test, by omega, tested, offsetFree, postPosition, beforeLen, beforeOffset,
      by simpa [zeroIff, zero] using postPC⟩
  · rw [ite_eq_right (fun h => zero (zeroIff.mp h))] at postPC
    have outputWithin := position.outputWithin
    have prefixRoom : (LimitCheck.copyPrefix.available nonzero).toNat = produced.size := by
      change (nonzero.regs.r11 - nonzero.regs.r9).toNat = _
      rw [postPosition.outputCursor, postPosition.outputStart]
      have distance := span_distance (outputBase initial.cpu) (before := 0) (after := produced.size)
        (by omega) (by have := entry.outputEnd; omega)
      simpa using distance
    obtain ⟨prefixChecked, bounds, boundsLen, prefixRun, prefixFree, tailPC, prefixRegs, prefixMem, prefixLive⟩ :=
      replay_limit .copyPrefix entry (postPosition.image entry) postLive postPC
    have prefixPosition := postPosition.after_rax prefixRegs prefixMem prefixLive
    have remaining : prefixChecked.regs.rdi = current.regs.rdi := by rw [prefixRegs]; exact beforeLen
    have offsetVal : prefixChecked.regs.rsi = current.regs.rsi := by rw [prefixRegs]; exact beforeOffset
    have offset : (LimitCheck.copyPrefix.amount nonzero).toNat = copyOffset current := by
      change nonzero.regs.rsi.toNat = _
      rw [sameRegs]
      rfl
    rw [prefixRoom, offset] at tailPC
    by_cases pastStart : produced.size < copyOffset current
    · exact ⟨prefixChecked, test ++ bounds, by simp [testLen, boundsLen], tested.append prefixRun,
        offsetFree.append prefixFree, prefixPosition, remaining, offsetVal, by simpa [pastStart] using tailPC⟩
    · rw [ite_eq_right pastStart] at tailPC
      have outputRoom : (LimitCheck.copyOutput.available prefixChecked).toNat = outputSize initial.cpu - produced.size := by
        change (prefixChecked.regs.r10 - prefixChecked.regs.r11).toNat = _
        rw [prefixPosition.outputEnd, prefixPosition.outputCursor]
        exact span_distance _ outputWithin (by have := entry.outputEnd; omega)
      obtain ⟨final, out, outLen, checkOut, outputFree, finalPC, regs, mem, live⟩ :=
        replay_limit .copyOutput entry (prefixPosition.image entry) prefixLive tailPC
      have finalPosition := prefixPosition.after_rax regs mem live
      have amount : (LimitCheck.copyOutput.amount prefixChecked).toNat = copyLength current := by
        change prefixChecked.regs.rdi.toNat = _
        rw [remaining]
        rfl
      rw [outputRoom, amount] at finalPC
      refine ⟨final, test ++ bounds ++ out, by simp [testLen, boundsLen, outLen],
        (tested.append prefixRun).append checkOut, (offsetFree.append prefixFree).append outputFree, finalPosition, by rw [regs]; exact remaining,
        by rw [regs]; exact offsetVal, ?_⟩
      by_cases tooLong : outputSize initial.cpu < produced.size + copyLength current
      · have invalid : outputSize initial.cpu - produced.size < copyLength current := by omega
        simpa [tooLong, invalid] using finalPC
      · have enough : ¬ outputSize initial.cpu - produced.size < copyLength current := by omega
        change final.rip = initial.cpu.rip + (if _ then 379#64 else 307#64) at finalPC
        simpa [zero, pastStart, tooLong, enough] using finalPC

theorem replay_copy_payload {initial : CallState} {current : Cpu} {consumed : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (position : Position initial.cpu current consumed produced)
    (pc : current.rip = initial.cpu.rip + 280#64)
    (positive : 0 < copyOffset current) (offsetFits : copyOffset current ≤ produced.size)
    (outputFits : produced.size + copyLength current ≤ outputSize initial.cpu) :
    ∃ final trace decoded, trace.length ≤ 8 * copyLength current + 18 ∧ Traced initial.cpu.rip trace current final ∧
      ScopedReads initial.cpu (writesSince initial.cpu current) trace ∧ metadataTrace initial.cpu trace = [] ∧
      copyBytes produced (copyOffset current) (copyLength current) = .ok decoded ∧
      LoopEntry initial.cpu final consumed decoded := by
  obtain ⟨checked, first, firstBound, validated, checksFree, ready, amount, offset, nextPC⟩ :=
    replay_copy_validation entry position pc
  have setupPC : checked.rip = initial.cpu.rip + 307#64 := by
    simpa [Nat.ne_of_gt positive, Nat.not_lt.mpr offsetFits, Nat.not_lt.mpr outputFits] using nextPC
  obtain ⟨prepared, second, secondLen, setup, setupFree, copiedPC, setupRegs, setupMem, setupLive⟩ :=
    replay_copy_setup entry (ready.image entry) ready.running setupPC
  have startPosition : Position initial.cpu prepared consumed produced := by
    apply ready.relocate setupMem setupLive <;> rw [setupRegs] <;> rfl
  have offEq : BitVec.ofNat 64 (copyOffset current) = checked.regs.rsi := by
    rw [offset, copyOffset, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have matchSource : prepared.regs.rcx = outputBase initial.cpu + BitVec.ofNat 64 (produced.size - copyOffset current) := by
    rw [setupRegs]
    change checked.regs.r11 - checked.regs.rsi = _
    rw [ready.outputCursor, ← offEq]
    have regroup (base endPos displacement : Val) :
        base + endPos - displacement = base + (endPos - displacement) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [regroup, BitVec.ofNat_sub_ofNat_of_le _ _ (by have := entry.outputEnd; omega) offsetFits]
  have count : prepared.regs.rdi = BitVec.ofNat 64 (copyLength current) := by
    rw [setupRegs]
    change checked.regs.rdi = _
    rw [amount, copyLength, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have work : CopyWork initial.cpu prepared consumed produced (copyOffset current) (copyLength current) :=
    ⟨setupLive, startPosition.sourceWithin, outputFits, positive, offsetFits, startPosition.sourceCursor,
      startPosition.outputCursor, startPosition.sourceEnd, startPosition.outputStart, startPosition.outputEnd,
      count, matchSource, startPosition.outputPrefix, startPosition.outside, startPosition.stack, startPosition.initialized⟩
  rw [offset] at copiedPC
  change prepared.rip = initial.cpu.rip + (if copyOffset current < 8 then 345#64 else 319#64) at copiedPC
  by_cases narrow : copyOffset current < 8
  · have bytePC : prepared.rip = initial.cpu.rip + 345#64 := by simpa only [narrow, ite_true] using copiedPC
    obtain ⟨final, rest, decoded, bound, loop, scope, bodyMetadata, reference, result⟩ := replay_byte_copy entry _ work bytePC
    exact ⟨final, first ++ second ++ rest, decoded, by simp only [List.length_append, secondLen]; omega,
      (validated.append setup).append loop,
      scopes_append position.outside (validated.append setup) ((checksFree.append setupFree).scopedReads _) scope,
      by simp [metadataTrace_append, checksFree.metadata_none, setupFree.metadata_none, bodyMetadata],
      reference, result⟩
  · have wordPC : prepared.rip = initial.cpu.rip + 319#64 := by simpa only [narrow, ite_false] using copiedPC
    obtain ⟨final, rest, decoded, bound, loop, scope, bodyMetadata, reference, result⟩ := replay_wide_copy entry _ work (by omega) wordPC
    exact ⟨final, first ++ second ++ rest, decoded, by simp only [List.length_append, secondLen]; omega,
      (validated.append setup).append loop,
      scopes_append position.outside (validated.append setup) ((checksFree.append setupFree).scopedReads _) scope,
      by simp [metadataTrace_append, checksFree.metadata_none, setupFree.metadata_none, bodyMetadata],
      reference, result⟩

end Snappy.UncompressBlock.X86_64
