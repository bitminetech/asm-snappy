import SnappyProofs.CompressBlock.X86_64CertifiedRound
import SnappyProofs.CompressBlock.X86_64Small

namespace Snappy.CompressBlock.X86_64

open X86 EthLib.Networking.Snappy

structure BodyComplete (p : BlockPlacement) (final : Cpu) (input output : ByteArray) : Prop where
  runtime : final.ms = none
  image : ImageLoaded p.code final.mem
  pc : final.rip = p.code + 840#64
  stack : final.regs.rsp = p.stack
  cursor : final.regs.r10 = p.output + BitVec.ofNat 64 output.size
  contents : spanBytes final.mem p.output output.size = output.toList
  reference : SnappyReference.blockElementsEncoding input output
  tight : output.size ≤ input.size + input.size / 15 + 1

private theorem byteArray_count (b : ByteArray) : b.toList.length = b.size := by
  rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]

theorem finalize_body {p : BlockPlacement} {tableBytes : Nat} {s : Cpu} {input out : ByteArray}
    (geometry : Geometry p) (body : BodyState p s input out)
    (pc : s.rip = p.code + 570#64) :
    ∃ t output n trace, Prefix p.code s t n trace ∧ n ≤ 8 * p.length + 21 ∧
      BodyComplete p t input output ∧ out.size ≤ output.size ∧ BodyFrame p s.mem t.mem output.size ∧ BodyTraceWithin p tableBytes trace ∧
      WrittenSpan trace (p.output + BitVec.ofNat 64 out.size) (output.size - out.size) := by
  have length : input.size = p.length := by rw [← body.source, inputView_size]
  have pending : s.regs.r13.toNat ≤ p.length := by
    have known := body.encoder.inRange
    rwa [length] at known
  have count : s.regs.r9.toNat ≤ 65536 := by rw [body.registers.length]; exact geometry.length
  have bytes : pendingLength s = p.length - s.regs.r13.toNat := by unfold pendingLength; rw [body.registers.length]
  have reserve : out.size + (pendingLength s + 3) ≤ tightOutput p.length :=
    budget_reserve pending body.encoder.budget (by rw [bytes]; omega)
  have code := geometry.code_out body.registers reserve
  have src := geometry.source_out body.registers reserve
  have inputApart : ∀ i < pendingLength s, ∀ j < pendingLength s + 3,
      literalSource s + BitVec.ofNat 64 i ≠ s.regs.r10 + BitVec.ofNat 64 j := by
    intro i hi j hj
    unfold literalSource
    have natWord : BitVec.ofNat 64 s.regs.r13.toNat = s.regs.r13 := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [← natWord, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact src _ (by rw [body.registers.length]; omega) j hj
  obtain ⟨t, n, trace, ran, steps, tPC, tLive, tImage, tStack, tCursor, tSpan, tAccesses, coverage⟩ :=
    finish_pending_literal body.image pc body.runtime geometry.canonicalCode count inputApart code
  let output := emitLiteral out input s.regs.r13.toNat input.size
  have tight : output.size ≤ input.size + input.size / 15 + 1 :=
    final_chunk_size out input s.regs.r13.toNat body.encoder.inRange body.encoder.tight
  have outputRef : SnappyReference.blockElementsEncoding input output :=
    body.encoder.finish (by rw [length]; have cap := geometry.length; omega)
  have forms : output.toList = out.toList ++ pendingOutput s := by
    have hi : s.regs.r13.toNat ≤ p.length := pending
    unfold output
    rw [length, ← body.source, literal_append_ref out hi (Nat.le_refl _)]
    unfold pendingOutput literalSource
    rw [bytes, body.registers.source]
    have natWord : BitVec.ofNat 64 s.regs.r13.toNat = s.regs.r13 := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [natWord]
    by_cases remaining : s.regs.r13.toNat < p.length
    · have positive : p.length - s.regs.r13.toNat ≠ 0 := by omega
      rw [ite_eq_left remaining, ite_eq_right positive]
    · have empty : p.length - s.regs.r13.toNat = 0 := by omega
      rw [ite_eq_right remaining, ite_eq_left empty]
  have outputLen : output.size = out.size + (pendingOutput s).length := by
    have len := congrArg List.length forms
    simpa only [byteArray_count, List.length_append] using len
  have outputFits : out.size + (pendingOutput s).length ≤ 2 ^ 64 := by
    have bound := tight
    rw [outputLen, length] at bound
    have size := geometry.length
    omega
  have actualWrite : WriteSpan s.mem t.mem (p.output + BitVec.ofNat 64 out.size) (pendingOutput s) := by
    rwa [body.registers.output] at tSpan
  have initial : spanBytes s.mem p.output out.toList.length = out.toList := by rw [byteArray_count]; exact body.contents
  have atEnd : WriteSpan s.mem t.mem (p.output + BitVec.ofNat 64 out.toList.length) (pendingOutput s) := by
    rw [byteArray_count]
    exact actualWrite
  have enough : out.toList.length + (pendingOutput s).length ≤ 2 ^ 64 := by rwa [byteArray_count]
  have kept := atEnd.extend initial enough
  rw [List.length_append, byteArray_count] at kept
  refine ⟨t, output, n, trace, ran, by omega, ⟨tLive, tImage, tPC, tStack.trans body.registers.stack, ?_, ?_, outputRef, tight⟩,
    by rw [outputLen]; omega, ?_, ?_, ?_⟩
  · rw [tCursor, body.registers.output, outputLen, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  · rw [outputLen, forms]
    exact kept
  · rw [outputLen]
    exact BodyFrame.alignedWrites actualWrite
  · have correctReads : DataTrace (ContainsByte s.regs.r8 s.regs.r9.toNat)
        (ContainsByte s.regs.r10 (pendingOutput s).length) trace := by
      apply tAccesses.weaken
      · intro address read
        unfold literalSource at read
        have natWord : BitVec.ofNat 64 s.regs.r13.toNat = s.regs.r13 := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rw [← natWord] at read
        apply read.shiftInto
        unfold pendingLength
        rw [body.registers.length]
        omega
      · exact fun _ touched => touched
    have fit : out.size + (pendingOutput s).length ≤ tightOutput p.length := by
      rw [← outputLen]
      have size := tight
      rw [length] at size
      unfold tightOutput
      omega
    exact body.registers.output_trace fit correctReads

  · rw [body.registers.output] at coverage
    rwa [outputLen, Nat.add_sub_cancel_left]

private theorem small_literal (s : Cpu) :
    let input := inputView s.mem s.regs.r8 s.regs.r9.toNat
    (smallOutput s).toByteArray = emitLiteral ByteArray.empty input 0 input.size := by
  let input := inputView s.mem s.regs.r8 s.regs.r9.toNat
  have size : input.size = s.regs.r9.toNat := inputView_size _ _ _
  have sizeBytes : (emitLiteral ByteArray.empty input 0 input.size).toList = smallOutput s := by
    unfold smallOutput
    by_cases zero : s.regs.r9 = 0
    · rw [ite_eq_left zero, size, zero]
      unfold emitLiteral
      have no : ¬0 < (0 : Val).toNat := by decide
      rw [ite_eq_right no, EthLib.Base.toList_eq_data_toList, ByteArray.data_empty]
    · rw [ite_eq_right zero, size]
      have nonempty : 0 < s.regs.r9.toNat := by
        apply Nat.pos_of_ne_zero
        intro empty
        exact zero (BitVec.eq_of_toNat_eq empty)
      have ref := literal_ref (m := s.mem) (source := s.regs.r8) (length := s.regs.r9.toNat)
        (lo := 0) (hi := s.regs.r9.toNat) nonempty (Nat.le_refl _)
      simpa using ref
  rw [← sizeBytes]
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [List.toList_data_toByteArray, ← EthLib.Base.toList_eq_data_toList]

theorem small_reference (s : Cpu) (short : s.regs.r9.toNat < 17) :
    SnappyReference.blockElementsEncoding (inputView s.mem s.regs.r8 s.regs.r9.toNat) (List.toByteArray (smallOutput s)) := by
  rw [small_literal s]
  exact (CertifiedPrefix.start _).finish (by rw [inputView_size]; omega)

theorem small_tight (s : Cpu) :
    (smallOutput s).toByteArray.size ≤ (inputView s.mem s.regs.r8 s.regs.r9.toNat).size +
      (inputView s.mem s.regs.r8 s.regs.r9.toNat).size / 15 + 1 := by
  rw [small_literal s]
  exact final_chunk_size ByteArray.empty _ 0 (Nat.zero_le _) (by decide)

end Snappy.CompressBlock.X86_64
