import SnappyProofs.Uncompress.ARM64PublicInputs
import SnappyProofs.Uncompress.ARM64DecoderScratch

namespace Snappy.Uncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (PublicEquivalent)

set_option maxHeartbeats 5000000 in
private theorem decoder_file {l r : Invocation} {lf rf : ReaderState} {lc rc : Nat}
    {lw rw : List Access} {lr rr : List ReaderEvent} {declared used : Nat}
    (le : Entry l) (re : Entry r) (same : PublicEq l r)
    (lrun : ReadTransition l lf lc lw lr) (rrun : ReadTransition r rf rc rw rr)
    (lp : readerAnswer l = some (declared, used)) (rp : readerAnswer r = some (declared, used))
    (lready : DecodeReady l (lengthCheck l.cpu.pc lf.cpu) declared used)
    (rready : DecodeReady r (lengthCheck r.cpu.pc rf.cpu) declared used) :
    (wipeScratch8 (calledBlock l.cpu.pc (lengthCheck l.cpu.pc lf.cpu))).regs =
      (wipeScratch8 (calledBlock r.cpu.pc (lengthCheck r.cpu.pc rf.cpu))).regs := by
  let a := lengthCheck l.cpu.pc lf.cpu
  let b := lengthCheck r.cpu.pc rf.cpu
  let aa := calledBlock l.cpu.pc a
  let bb := calledBlock r.cpu.pc b
  have view := public_addresses same
  have frame : (frameRegion l).base = (frameRegion r).base := congrArg WrapperAddresses.frame view
  have stack : a.sp = b.sp := lready.stack.trans (frame.trans rready.stack.symm)
  have out : a.readReg64 .x19 = b.readReg64 .x19 := lready.outputReg.trans (same.output.trans rready.outputReg.symm)
  have input : l.input.base = r.input.base := congrArg Snappy.ReadLength.ARM64.Region.base same.input
  have src : blockBaseWord a = blockBaseWord b := by
    unfold blockBaseWord
    rw [lready.sourceWord, rready.sourceWord, lready.consumed, rready.consumed, input]
  have originalCount : a.mem.read64 (a.sp + 104#64) = b.mem.read64 (b.sp + 104#64) := by
    apply BitVec.eq_of_toNat_eq
    rw [lready.countWord, rready.countWord, public_reader_length same]
  have len : blockCountWord a = blockCountWord b := by
    unfold blockCountWord
    rw [originalCount, lready.consumed, rready.consumed]
  have ⟨_, llen, lused⟩ := reader_length_values lp lrun.reference
  have ⟨_, rlen, rused⟩ := reader_length_values rp rrun.reference
  have rawN : lf.cpu.mem.read64 (lf.cpu.sp + 112#64) = rf.cpu.mem.read64 (rf.cpu.sp + 112#64) := by
    rw [returned_stack lrun.abi, returned_stack rrun.abi, llen, rlen]
  have rawUsed : lf.cpu.mem.read64 (lf.cpu.sp + 120#64) = rf.cpu.mem.read64 (rf.cpu.sp + 120#64) := by
    rw [returned_stack lrun.abi, returned_stack rrun.abi, lused, rused]
  have rawCapacity : lf.cpu.mem.read64 (lf.cpu.readReg64 .x19) =
      rf.cpu.mem.read64 (rf.cpu.readReg64 .x19) := by
    rw [returned_output le lrun.abi, returned_output re rrun.abi, reader_capacity_word le lrun.reference,
      reader_capacity_word re rrun.reference, same.capacity]
  apply RegFile.ext
  funext index
  change (if index = 8#5 then 0 else aa.regs.read index) =
    (if index = 8#5 then 0 else bb.regs.read index)
  by_cases dead : index = 8#5
  · rw [ite_eq_left dead, ite_eq_left dead]
  · rw [ite_eq_right dead, ite_eq_right dead, block_register_file, block_register_file,
      same.code, stack, out, src, len]
    have fallback : index ≠ 0#5 → index ≠ 1#5 → index ≠ 2#5 → index ≠ 3#5 → index ≠ 7#5 →
        a.regs.read index = b.regs.read index := by
      intro z one two three seven
      rw [guard_register_file, guard_register_file, rawN, rawUsed, rawCapacity]
      by_cases four : index = 4#5
      · simp [four]
      by_cases five : index = 5#5
      · simp [five]
      by_cases six : index = 6#5
      · simp [six]
      have high : 8 < index.toNat := by
        have zNat : index.toNat ≠ 0 := fun value => z (BitVec.eq_of_toNat_eq value)
        have oneNat : index.toNat ≠ 1 := fun value => one (BitVec.eq_of_toNat_eq value)
        have twoNat : index.toNat ≠ 2 := fun value => two (BitVec.eq_of_toNat_eq value)
        have threeNat : index.toNat ≠ 3 := fun value => three (BitVec.eq_of_toNat_eq value)
        have fourNat : index.toNat ≠ 4 := fun value => four (BitVec.eq_of_toNat_eq value)
        have fiveNat : index.toNat ≠ 5 := fun value => five (BitVec.eq_of_toNat_eq value)
        have sixNat : index.toNat ≠ 6 := fun value => six (BitVec.eq_of_toNat_eq value)
        have sevenNat : index.toNat ≠ 7 := fun value => seven (BitVec.eq_of_toNat_eq value)
        have deadNat : index.toNat ≠ 8 := fun value => dead (BitVec.eq_of_toNat_eq value)
        omega
      rw [ite_eq_right six, ite_eq_right six, ite_eq_right five, ite_eq_right five,
        ite_eq_right four, ite_eq_right four, reader_kept_file index high lrun.abi,
        reader_kept_file index high rrun.abi, reader_file le, reader_file re]
      rw [same.code, frame, same.length, input, same.output, same.registers]
    by_cases explicit : index ∈ [30#5, 1#5, 0#5, 7#5, 3#5, 2#5]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at explicit
      rcases explicit with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at explicit
      obtain ⟨lr, one, zero, seven, three, two⟩ := explicit
      simpa only [lr, one, zero, seven, three, two, ite_false] using fallback zero one two three seven

private theorem decoder_flags {l r : Invocation} {lf rf : ReaderState} {lc rc : Nat}
    {lw rw : List Access} {lr rr : List ReaderEvent} {declared used : Nat}
    (le : Entry l) (re : Entry r) (same : PublicEq l r)
    (lrun : ReadTransition l lf lc lw lr) (rrun : ReadTransition r rf rc rw rr)
    (lp : readerAnswer l = some (declared, used)) (rp : readerAnswer r = some (declared, used))
    (_lready : DecodeReady l (lengthCheck l.cpu.pc lf.cpu) declared used)
    (_rready : DecodeReady r (lengthCheck r.cpu.pc rf.cpu) declared used) :
    (wipeScratch8 (calledBlock l.cpu.pc (lengthCheck l.cpu.pc lf.cpu))).pstate =
      (wipeScratch8 (calledBlock r.cpu.pc (lengthCheck r.cpu.pc rf.cpu))).pstate := by
  let a := lengthCheck l.cpu.pc lf.cpu
  let b := lengthCheck r.cpu.pc rf.cpu
  let aa := calledBlock l.cpu.pc a
  let bb := calledBlock r.cpu.pc b
  have ⟨_, llen, _⟩ := reader_length_values lp lrun.reference
  have ⟨_, rlen, _⟩ := reader_length_values rp rrun.reference
  have rawN : lf.cpu.mem.read64 (lf.cpu.sp + 112#64) = rf.cpu.mem.read64 (rf.cpu.sp + 112#64) := by
    rw [returned_stack lrun.abi, returned_stack rrun.abi, llen, rlen]
  have rawCapacity : lf.cpu.mem.read64 (lf.cpu.readReg64 .x19) =
      rf.cpu.mem.read64 (rf.cpu.readReg64 .x19) := by
    rw [returned_output le lrun.abi, returned_output re rrun.abi, reader_capacity_word le lrun.reference,
      reader_capacity_word re rrun.reference, same.capacity]
  change aa.pstate = bb.pstate
  rw [block_flags, block_flags, guard_flags, guard_flags, rawCapacity, rawN]

set_option maxHeartbeats 7000000 in
theorem public_decoder_call {l r : Invocation} {lf rf : ReaderState} {lc rc : Nat}
    {lw rw : List Access} {lr rr : List ReaderEvent} {declared used : Nat}
    (le : Entry l) (re : Entry r) (same : PublicEq l r)
    (lrun : ReadTransition l lf lc lw lr) (rrun : ReadTransition r rf rc rw rr)
    (lp : readerAnswer l = some (declared, used)) (rp : readerAnswer r = some (declared, used))
    (lready : DecodeReady l (lengthCheck l.cpu.pc lf.cpu) declared used)
    (rready : DecodeReady r (lengthCheck r.cpu.pc rf.cpu) declared used) :
    PublicEquivalent
      (wipeScratch8 (calledBlock l.cpu.pc (lengthCheck l.cpu.pc lf.cpu)))
      (wipeScratch8 (calledBlock r.cpu.pc (lengthCheck r.cpu.pc rf.cpu))) := by
  let aa := calledBlock l.cpu.pc (lengthCheck l.cpu.pc lf.cpu)
  let bb := calledBlock r.cpu.pc (lengthCheck r.cpu.pc rf.cpu)
  have frame : (frameRegion l).base = (frameRegion r).base := congrArg WrapperAddresses.frame (public_addresses same)
  have input : l.input.base = r.input.base := congrArg Snappy.ReadLength.ARM64.Region.base same.input
  have layoutL := decoder_layout lready lp
  have layoutR := decoder_layout rready rp
  have readSizes : aa.mem.read64 (Snappy.UncompressBlock.ARM64.sourceSpan aa + 8#64) =
      bb.mem.read64 (Snappy.UncompressBlock.ARM64.sourceSpan bb + 8#64) := by
    apply BitVec.eq_of_toNat_eq
    change Snappy.UncompressBlock.ARM64.sourceSize aa = Snappy.UncompressBlock.ARM64.sourceSize bb
    rw [layoutL.inputSize, layoutR.inputSize, public_reader_length same]
  have outSizes : aa.mem.read64 (Snappy.UncompressBlock.ARM64.outputSpan aa + 8#64) =
      bb.mem.read64 (Snappy.UncompressBlock.ARM64.outputSpan bb + 8#64) := by
    apply BitVec.eq_of_toNat_eq
    change Snappy.UncompressBlock.ARM64.outputSize aa = Snappy.UncompressBlock.ARM64.outputSize bb
    rw [layoutL.outSize, layoutR.outSize]
  have wordProjection : Snappy.UncompressBlock.ARM64.spanWords aa = Snappy.UncompressBlock.ARM64.spanWords bb := by
    unfold Snappy.UncompressBlock.ARM64.spanWords
    change [Snappy.UncompressBlock.ARM64.sourceBase aa,
      aa.mem.read64 (Snappy.UncompressBlock.ARM64.sourceSpan aa + 8#64), Snappy.UncompressBlock.ARM64.outputBase aa,
      aa.mem.read64 (Snappy.UncompressBlock.ARM64.outputSpan aa + 8#64)] = _
    rw [layoutL.inputBase, layoutR.inputBase, input, layoutL.outBase, layoutR.outBase, same.output, readSizes, outSizes]
    rfl
  have leftMetadata : Snappy.UncompressBlock.ARM64.publicEncoding aa = blockMetadata l := by
    unfold Snappy.UncompressBlock.ARM64.publicEncoding blockMetadata
    rw [decoder_reads_suffix le lp lready, layoutL.outSize, layoutL.inputSize, lp]
    have fits : ¬l.capacity < 24 + declared := Nat.not_lt.mpr lready.capacity
    simp only [fits, ite_false, List.length_drop]
  have rightMetadata : Snappy.UncompressBlock.ARM64.publicEncoding bb = blockMetadata r := by
    unfold Snappy.UncompressBlock.ARM64.publicEncoding blockMetadata
    rw [decoder_reads_suffix re rp rready, layoutR.outSize, layoutR.inputSize, rp]
    have fits : ¬r.capacity < 24 + declared := Nat.not_lt.mpr rready.capacity
    simp only [fits, ite_false, List.length_drop]
  have base : (wipeScratch8 aa).pc = (wipeScratch8 bb).pc := by
    change blockBase l.cpu.pc = blockBase r.cpu.pc
    rw [same.code]
  exact ⟨base, layoutL.stack.trans (frame.trans layoutR.stack.symm), decoder_file le re same lrun rrun lp rp lready rready,
    decoder_flags le re same lrun rrun lp rp lready rready,
    wordProjection, leftMetadata.trans (same.metadata.trans rightMetadata.symm)⟩

end Snappy.Uncompress.ARM64
