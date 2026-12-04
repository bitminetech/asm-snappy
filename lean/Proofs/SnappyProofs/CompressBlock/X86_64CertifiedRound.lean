import SnappyProofs.CompressBlock.X86_64BodyGeometry
import SnappyProofs.CompressBlock.X86_64MatchRound
import SnappyProofs.CompressBlock.X86_64Refresh

namespace Snappy.CompressBlock.X86_64

open X86 EthLib.Networking.Snappy

structure BodyState (p : BlockPlacement) (s : Cpu) (input output : ByteArray) : Prop where
  runtime : s.ms = none
  image : ImageLoaded p.code s.mem
  registers : BodyRegisters p s output.size
  source : inputView s.mem p.source p.length = input
  contents : spanBytes s.mem p.output output.size = output.toList
  encoder : CertifiedPrefix input output s.regs.r13.toNat

inductive AfterMatch (p : BlockPlacement) (s : Cpu) (level : Nat) : Prop where
  | tail (pc : s.rip = p.code + 570#64)
  | refresh (pc : s.rip = p.code + 488#64) (invariant : RefreshState s level)

private theorem input_size {p : BlockPlacement} {s : Cpu} {input output : ByteArray} (body : BodyState p s input output) :
    input.size = p.length := by rw [← body.source, inputView_size]

private theorem output_size (b : ByteArray) : b.toList.length = b.size := by
  rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]

private theorem match_saved_layout {s t : Cpu}
    (saved : matchOutputSaved t.regs = matchOutputSaved s.regs) :
    t.regs.r8 = s.regs.r8 ∧ t.regs.r9 = s.regs.r9 ∧ t.regs.rsi = s.regs.rsi ∧ t.regs.rsp = s.regs.rsp ∧
      t.regs.r12 = s.regs.r12 ∧ t.regs.rcx = s.regs.rcx := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (matchOutputSaved t.regs).r8 = (matchOutputSaved s.regs).r8; exact congrArg Regs.r8 saved
  · change (matchOutputSaved t.regs).r9 = (matchOutputSaved s.regs).r9; exact congrArg Regs.r9 saved
  · change (matchOutputSaved t.regs).rsi = (matchOutputSaved s.regs).rsi; exact congrArg Regs.rsi saved
  · change (matchOutputSaved t.regs).rsp = (matchOutputSaved s.regs).rsp; exact congrArg Regs.rsp saved
  · change (matchOutputSaved t.regs).r12 = (matchOutputSaved s.regs).r12; exact congrArg Regs.r12 saved
  · change (matchOutputSaved t.regs).rcx = (matchOutputSaved s.regs).rcx; exact congrArg Regs.rcx saved

private theorem match_output_limit {s : Cpu} {n : Nat} (minimum : 4 ≤ n)
    (available : n ≤ s.regs.r9.toNat - s.regs.r14.toNat) (fit : literalCount s ≤ 65536) :
    (matchRoundOutput s n).length ≤ matchReserve s := by
  have lit := pendingMatchLiteral_length fit
  have copies := copyOutput_max (s.regs.r14.toNat - s.regs.rdi.toNat) n minimum
  unfold matchRoundOutput matchReserve copyReserve copyChunkCount at *
  rw [List.length_append]
  omega

private theorem match_round_literal {p : BlockPlacement} {s : Cpu} {input out : ByteArray}
    (body : BodyState p s input out) (pending : s.regs.r13.toNat ≤ s.regs.r14.toNat)
    (inside : s.regs.r14.toNat ≤ p.length) :
    (emitLiteral out input s.regs.r13.toNat s.regs.r14.toNat).toList =
      out.toList ++ pendingMatchLiteral s := by
  rw [← body.source]
  have form := literal_append_ref (m := s.mem) (source := p.source) out pending inside
  rw [form, pendingMatchLiteral, literalOutput, literalCount, literalSource, body.registers.source]
  have same : BitVec.ofNat 64 s.regs.r13.toNat = s.regs.r13 := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [same]

private theorem geometry_match_budget {p : BlockPlacement} {s : Cpu} {input out : ByteArray}
    (body : BodyState p s input out) (matchWord : MatchedWord s) (next : s.regs.r13.toNat ≤ s.regs.r14.toNat) :
    out.size + matchReserve s ≤ SnappyReference.blockBound p.length := by
  have inside := body.encoder.inRange
  rw [input_size body] at inside
  have current := matchWord.fits
  rw [body.registers.length] at current
  apply budget_reserve inside body.encoder.budget
  have capacity := copyReserve_within (s.regs.r9.toNat - s.regs.r14.toNat) (by rw [body.registers.length]; omega)
  unfold matchReserve literalCount
  rw [body.registers.length]
  rw [body.registers.length] at capacity
  omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
/-- The complete linked match round advances the EthLib decoding
certificate and the actual pending literal position. -/
theorem certified_match_round {p : BlockPlacement} {s : Cpu} {input out : ByteArray} {level : Nat}
    (geometry : Geometry p) (body : BodyState p s input out) (phase : MatchEntry p.code s)
    (matchWord : MatchedWord s) (levelFit : level ≤ 6)
    (prior : PriorTable s.mem p.table (tableCapacity level) (s.regs.r14.toNat + 1))
    (margin : s.regs.r12.toNat = p.length - 15) (shift : s.regs.rcx.toNat = tableShift level) :
    ∃ t next n trace, Prefix p.code s t n trace ∧ n ≤ 24 * p.length + 54 ∧
      BodyState p t input next ∧ s.regs.r13.toNat < t.regs.r13.toNat ∧ out.size ≤ next.size ∧
      BodyFrame p s.mem t.mem next.size ∧ AfterMatch p t level ∧ BodyTraceWithin p (2 * tableCapacity level) trace ∧
      WrittenSpan trace (p.output + BitVec.ofNat 64 out.size) (next.size - out.size) := by
  have ordered : s.regs.r13.toNat ≤ s.regs.r14.toNat := by
    cases phase with
    | literal _ h => exact Nat.le_of_lt h
    | adjacent _ h => rw [h]; exact Nat.le_refl _
  have reserved := geometry_match_budget body matchWord ordered
  have count : s.regs.r9.toNat ≤ 65536 := by rw [body.registers.length]; exact geometry.length
  have currentInside := matchWord.fits
  have earlier := matchWord.ordered
  have wroteBound := geometry.source_out body.registers reserved
  have codeBound := geometry.code_out body.registers reserved
  obtain ⟨a, matched, bodySteps, first, encoded, cost, aPC, aLive, aSaved, min, aPos, aWithin,
    agrees, aDest, wrote, roundData, coverage⟩ := emit_match_round body.image body.runtime phase matchWord count geometry.canonicalCode
      wroteBound codeBound
  let bytes := matchRoundOutput s matched
  let next := emitCopies (s.regs.r14.toNat - s.regs.rdi.toNat)
    (emitLiteral out input s.regs.r13.toNat s.regs.r14.toNat) matched
  have nextList : next.toList = out.toList ++ bytes := by
    unfold next bytes matchRoundOutput
    rw [copies_append_ref, match_round_literal body ordered (by rw [← body.registers.length]; omega), List.append_assoc]
  have nextLen : next.size = out.size + bytes.length := by
    have size := congrArg List.length nextList
    simpa only [output_size, List.length_append] using size
  have countFit : literalCount s ≤ 65536 := by unfold literalCount; omega
  have bytesFit : bytes.length ≤ matchReserve s :=
    match_output_limit min (by omega) countFit
  have outputFits : out.size + bytes.length ≤ SnappyReference.blockBound p.length := by omega
  have aPosInput : s.regs.r14.toNat + matched ≤ input.size := by
    rw [input_size body, ← body.registers.length]
    omega
  have aImage : ImageLoaded p.code a.mem := by
    apply image_after_span body.image wrote
    intro i hi
    rintro ⟨j, hj, hit⟩
    change j < bytes.length at hj
    exact codeBound j (by omega) i hi hit
  have actualWrite : WriteSpan s.mem a.mem (p.output + BitVec.ofNat 64 out.size) bytes := by
    rwa [body.registers.output] at wrote
  have aContents : spanBytes a.mem p.output next.size = next.toList := by
    rw [nextList, nextLen]
    have initial : spanBytes s.mem p.output out.toList.length = out.toList := by rw [output_size]; exact body.contents
    have atEnd : WriteSpan s.mem a.mem (p.output + BitVec.ofNat 64 out.toList.length) bytes := by
      rw [output_size]
      exact actualWrite
    have enough : out.toList.length + bytes.length ≤ 2 ^ 64 := by
      rw [output_size]
      unfold SnappyReference.blockBound at outputFits
      have limit := geometry.length
      omega
    have grown := atEnd.extend initial enough
    rw [List.length_append, output_size] at grown
    exact grown
  have frame : BodyFrame p s.mem a.mem next.size := by
    rw [nextLen]
    exact BodyFrame.alignedWrites actualWrite
  have inputRead : inputView a.mem p.source p.length = input := (BodyFrame.source geometry frame (by rwa [nextLen])).trans body.source
  have outputPast : a.regs.r10 = p.output + BitVec.ofNat 64 next.size := by
    rw [aDest, body.registers.output, nextLen, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have sourceMatches : ∀ i < matched,
      s.mem.read (p.source + BitVec.ofNat 64 (s.regs.r14.toNat + i)) =
      s.mem.read (p.source + BitVec.ofNat 64 (s.regs.rdi.toNat + i)) := by
    intro i hi
    have same := (agrees i hi).symm
    unfold sourceByte at same
    rwa [body.registers.source] at same
  have cert : CertifiedPrefix input next (s.regs.r14.toNat + matched) := by
    apply body.encoder.advance ordered (by rw [input_size body]; have cap := geometry.length; omega) aPosInput min
      (by omega) (by unfold copyTwoOffsetBound; omega) (by omega)
    rw [← body.source]
    exact match_certifies earlier (by rw [← body.registers.length]; omega) sourceMatches
  obtain ⟨t, second, checked, tLive, tMem, tRegs, tPC, guardData⟩ :=
    after_copy_guard aImage aPC aLive (geometry.canonicalCode _ (by decide))
  have ⟨source, size, table, stack, limit, rcx⟩ := match_saved_layout aSaved
  have tPosition : t.regs.r14 = a.regs.r14 := by rw [tRegs]; rfl
  have tPending : t.regs.r13 = a.regs.r14 := by rw [tRegs]; rfl
  have finalLayout : BodyRegisters p t next.size := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [tRegs]; exact source.trans body.registers.source
    · rw [tRegs]; exact (congrArg BitVec.toNat size).trans body.registers.length
    · rw [tRegs]; exact table.trans body.registers.table
    · rw [tRegs]; exact outputPast
    · rw [tRegs]; exact stack.trans body.registers.stack
  have tIn : BodyState p t input next := by
    refine ⟨tLive, by rwa [tMem], finalLayout, by rwa [tMem], by rwa [tMem], ?_⟩
    rwa [tPending, aPos]
  have cap := (tableCapacity_bounds levelFit).2
  have tableRemains : PriorTable a.mem p.table (tableCapacity level) (s.regs.r14.toNat + 1) :=
    BodyFrame.preserveTable geometry actualWrite outputFits cap prior
  have pendingGrows : s.regs.r13.toNat < t.regs.r13.toNat := by rw [tPending, aPos]; omega
  have measured : bodySteps + 3 ≤ 24 * p.length + 54 := by
    unfold copyChunkCount literalCount at cost
    have loaded := body.registers.length
    omega
  refine ⟨t, next, bodySteps + 3, first ++ second, encoded.append checked, measured, tIn, pendingGrows,
    by rw [nextLen]; omega, by rwa [tMem], ?_, ?_, ?_⟩
  · by_cases continues : a.regs.r14.toNat < a.regs.r12.toNat
    · rw [ite_eq_left continues] at tPC
      refine .refresh tPC ⟨?_, ?_, tPending.trans tPosition.symm, ?_, ?_, ?_, ?_⟩
      · rw [finalLayout.length]
        exact geometry.length
      · rw [tPosition, aPos]
        omega
      · rw [finalLayout.length, tRegs]
        change a.regs.r12.toNat = _
        rw [limit, margin]
      · rw [tRegs]
        exact continues
      · rw [tRegs]
        change a.regs.rcx.toNat = tableShift level
        rw [rcx]
        exact shift
      · rw [tMem, finalLayout.table, tPosition]
        exact fun i hi => Nat.lt_of_lt_of_le (tableRemains i hi) (by rw [aPos]; omega)
    · rw [ite_eq_right continues] at tPC
      exact .tail tPC
  · exact (body.registers.output_trace outputFits roundData).append
      (guardData.weaken (fun _ bad => bad.elim) (fun _ bad => bad.elim))
  · rw [body.registers.output] at coverage
    rw [nextLen, Nat.add_sub_cancel_left]
    exact coverage.followed

end Snappy.CompressBlock.X86_64
