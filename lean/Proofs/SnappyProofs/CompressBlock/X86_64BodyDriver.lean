import SnappyProofs.CompressBlock.X86_64Ownership
import SnappyProofs.CompressBlock.X86_64BodyControl
import SnappyProofs.CompressBlock.X86_64BodyFinish

namespace Snappy.CompressBlock.X86_64

open X86

def bodyRoundBound (n : Nat) : Nat := 64 * n + 160

/-- Between successive committed matches, the linked machine either
finishes or strictly advances the pending position. -/
theorem search_finishes {p : BlockPlacement} {s : Cpu} {input out : ByteArray} {level : Nat}
    (g : Geometry p) (body : BodyState p s input out) (phase : SearchPhase p s level) (fit : level ≤ 6) :
    ∃ t output n trace, Prefix p.code s t n trace ∧
      n ≤ bodyRoundBound p.length * (p.length - s.regs.r13.toNat + 1) ∧
      BodyComplete p t input output ∧ out.size ≤ output.size ∧ BodyFrame p s.mem t.mem output.size ∧
      BodyTraceWithin p (2 * tableCapacity level) trace ∧
      WrittenSpan trace (p.output + BitVec.ofNat 64 out.size) (output.size - out.size) := by
  generalize remaining : p.length - s.regs.r13.toNat = fuel
  induction fuel using Nat.strongRecOn generalizing s out with
  | _ fuel ih =>
    obtain ⟨a, n₁, first, searched, firstCost, aBody, pending, firstFrame, result, searchData⟩ :=
      dispatch_search g body phase fit
    have nextCost : bodyRoundBound p.length ≤ bodyRoundBound p.length * (fuel + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    cases result with
    | tail finalPC =>
      obtain ⟨t, output, n₂, second, finished, finalCost, complete, grows, finalFrame, finalData, finalCoverage⟩ :=
        finalize_body (tableBytes := 2 * tableCapacity level) g aBody finalPC
      refine ⟨t, output, n₁ + n₂, first ++ second, searched.append finished, ?_, complete, grows, ?_, searchData.append finalData, finalCoverage.prepend⟩
      · unfold bodyRoundBound at nextCost ⊢
        omega
      · exact firstFrame.thenWithin finalFrame (Nat.zero_le _)
    | matched matchFound =>
      obtain ⟨b, bytes, n₂, second, emitted, roundCost, bBody, advanced, grows, secondFrame, after, matchData, matchCoverage⟩ :=
        certified_match_round g aBody matchFound.phase matchFound.word fit matchFound.table matchFound.margin matchFound.shift
      have bFrame := firstFrame.thenWithin secondFrame (Nat.zero_le _)
      have bProgress : s.regs.r13.toNat < b.regs.r13.toNat := by rwa [pending] at advanced
      cases after with
      | tail finalPC =>
        obtain ⟨t, output, n₃, third, finished, finalCost, complete, more, finalFrame, finalData, finalCoverage⟩ :=
          finalize_body (tableBytes := 2 * tableCapacity level) g bBody finalPC
        refine ⟨t, output, n₁ + (n₂ + n₃), first ++ (second ++ third), searched.append (emitted.append finished),
          ?_, complete, Nat.le_trans grows more, bFrame.thenWithin finalFrame more,
          searchData.append (matchData.append finalData), (matchCoverage.appendOutput finalCoverage grows more).prepend⟩
        unfold bodyRoundBound at nextCost ⊢
        omega
      | refresh refreshPC refreshInv =>
        obtain ⟨c, n₃, third, reentered, refreshCost, cBody, cPending, cFrame, cPhase, refreshData⟩ :=
          restart_body_search g bBody fit refreshPC refreshInv
        have less : p.length - c.regs.r13.toNat < fuel := by
          have inside := cBody.encoder.inRange
          have same : input.size = p.length := by rw [← cBody.source, inputView_size]
          rw [same] at inside
          rw [cPending] at inside ⊢
          omega
        obtain ⟨t, output, rest, fourth, completed, restCost, complete, more, finalFrame, finalData, finalCoverage⟩ :=
          ih _ less cBody cPhase rfl
        have restLe : rest ≤ bodyRoundBound p.length * fuel := by
          exact Nat.le_trans restCost (Nat.mul_le_mul_left _ (by omega))
        have immediate : n₁ + (n₂ + n₃) ≤ bodyRoundBound p.length := by
          unfold bodyRoundBound
          omega
        refine ⟨t, output, n₁ + (n₂ + (n₃ + rest)), first ++ (second ++ (third ++ fourth)),
          searched.append (emitted.append (reentered.append completed)), ?_, complete, Nat.le_trans grows more, ?_, searchData.append (matchData.append (refreshData.append finalData)),
          (matchCoverage.appendOutput finalCoverage.prepend grows more).prepend⟩
        · rw [Nat.mul_add, Nat.mul_one]
          omega
        · exact bFrame.thenWithin (cFrame.thenWithin finalFrame (Nat.zero_le _)) more

def bodyRetirementBound (n : Nat) : Nat :=
  16445 + bodyRoundBound n * (n + 1)

private theorem table_frame_zero {p : BlockPlacement} {s t : Cpu} {level : Nat} (fits : level ≤ 6)
    (agrees : OutsideTableFrame p.table (tableCapacity level) s.mem t.mem) :
    BodyFrame p s.mem t.mem 0 :=
  BodyFrame.table (tableCapacity_bounds fits).2 agrees

/-- The exact linked compressor body covers every admitted input size.
The final cursor points just past an EthLib-certified element stream. -/
theorem compress_block_body {p : BlockPlacement} {s : Cpu} (g : Geometry p)
    (image : ImageLoaded p.code s.mem) (pc : s.rip = p.code + 28#64) (live : s.ms = none)
    (entry : BodyRegisters p s 0) :
    ∃ t output n trace, Prefix p.code s t n trace ∧ n ≤ bodyRetirementBound p.length ∧
      BodyComplete p t (inputView s.mem p.source p.length) output ∧ BodyFrame p s.mem t.mem output.size ∧
      BodyTrace p trace ∧ WrittenSpan trace p.output output.size ∧
      (∀ known : Val → Prop, (∀ addr, ContainsByte p.source p.length addr → known addr) →
        ScopedPrefix p.code known s t n trace (KnownAfter known trace) ∧ ReadHistory known trace) := by
  let input := inputView s.mem p.source p.length
  by_cases short : s.regs.r9.toNat < 17
  · have room : 0 + (s.regs.r9.toNat + 3) ≤ tightOutput p.length := by
      unfold tightOutput
      rw [entry.length]
      omega
    obtain ⟨t, n, trace, ran, cost, tPC, tLive, tImage, stack, cursor, written, smallTrace, smallCoverage⟩ :=
      emit_small_block image pc live short g.canonicalCode (g.source_out entry room) (g.code_out entry room)
    let output := (smallOutput s).toByteArray
    have outputList : output.toList = smallOutput s := by
      rw [EthLib.Base.toList_eq_data_toList, List.toList_data_toByteArray]
    have outputSize : output.size = (smallOutput s).length := by
      have count := congrArg List.length outputList
      rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data] at count
      exact count
    have reference : SnappyReference.blockElementsEncoding input output := by
      unfold input output
      rw [← entry.source, ← entry.length]
      exact small_reference s short
    have aCursor : t.regs.r10 = p.output + BitVec.ofNat 64 output.size := by
      rw [cursor, entry.output, outputSize]
      simp
    have outputWrite : WriteSpan s.mem t.mem p.output output.toList := by
      rw [outputList]
      rw [entry.output] at written
      simpa using written
    have lengths : output.toList.length = output.size := by
      rw [outputList, outputSize]
    have tight : output.size ≤ input.size + input.size / 15 + 1 := by
      unfold output input
      rw [← entry.source, ← entry.length]
      exact small_tight s
    have completed : BodyComplete p t input output :=
      ⟨tLive, tImage, tPC, stack.trans entry.stack, aCursor, by rw [← lengths]; exact outputWrite.contents, reference, tight⟩
    have frame : BodyFrame p s.mem t.mem output.size :=
      ⟨fun address away _ => outputWrite.outside address (by rwa [lengths])⟩
    unfold bodyRetirementBound
    rw [entry.length] at cost
    have shortLength : p.length < 17 := entry.length ▸ short
    rw [entry.source, entry.length, entry.output] at smallTrace
    change DataTrace _ (ContainsByte (p.output + 0#64) _) _ at smallTrace
    rw [BitVec.add_zero] at smallTrace
    have fits := smallOutput_length s short
    rw [entry.length] at fits
    refine ⟨t, output, n, trace, ran, by omega, completed, frame, ?_, ?_, ?_⟩
    · exact smallTrace.weaken (fun _ inside => .inl inside)
        (fun _ inside => .inl (inside.widen (Nat.le_trans fits (by simpa only [entry.length, Nat.zero_add] using room))))
    · rw [entry.output] at smallCoverage
      change WrittenSpan _ (p.output + 0#64) _ at smallCoverage
      rwa [BitVec.add_zero, ← outputSize] at smallCoverage
    · intro known source
      exact ⟨ran.scope_past_saves ⟨28, by decide, by decide, pc⟩ smallTrace source,
        ReadHistory.from_bounds smallTrace source⟩
  · have large : 17 ≤ s.regs.r9.toNat := by omega
    have code : TableCodeSeparate p.code s.regs.rsi 16384 := by rw [entry.table]; exact g.codeTable
    have tableFit : s.regs.rsi.toNat + 32768 < 2 ^ 64 := by rw [entry.table]; exact g.tableFit
    have lengthFits : s.regs.r9.toNat ≤ 65536 := by rw [entry.length]; exact g.length
    obtain ⟨a, level, n₁, first, started, startCost, aPC, aLive, aImage, layout, chosen, aPos, pending, inv, frame, startData, clearedAll⟩ :=
      initialize_search image pc live large lengthFits tableFit g.canonicalCode code
    rw [entry.table] at frame
    have before := table_frame_zero chosen.within frame
    have body : BodyState p a input ByteArray.empty := by
      refine ⟨aLive, aImage, entry.follow layout, (BodyFrame.source g before (Nat.zero_le _)), ?_, ?_⟩
      · rw [ByteArray.toList_empty, ByteArray.size_empty]
        rfl
      · rw [pending]
        exact CertifiedPrefix.start input
    obtain ⟨t, output, n₂, second, finished, cost, complete, _, after, afterData, outputCoverage⟩ :=
      search_finishes g body (.scanning aPC inv) chosen.within
    have start : p.length - a.regs.r13.toNat + 1 = p.length + 1 := by rw [pending]; rfl
    rw [start] at cost
    have startedTight := entry.probe_trace_tight (startData.weaken (fun _ hit => .inl hit) (fun _ hit => hit))
    have tableCap := (tableCapacity_bounds chosen.within).2
    refine ⟨t, output, n₁ + n₂, first ++ second, started.append finished, ?_, complete, ?_,
      BodyTraceWithin.widen (startedTight.append afterData) (by omega), ?_, ?_⟩
    · unfold bodyRetirementBound
      omega
    · exact before.thenWithin after (Nat.zero_le _)
    · change WrittenSpan _ (p.output + 0#64) (output.size - 0) at outputCoverage
      rw [BitVec.add_zero, Nat.sub_zero] at outputCoverage
      exact outputCoverage.prepend
    · intro known source
      rw [entry.source, entry.length] at startData
      have initial := started.scope_past_saves ⟨28, by decide, by decide, pc⟩ startData source
      have tailReads : ∀ loc, BodyReadsWithin p (2 * tableCapacity level) loc → KnownAfter known first loc := by
        intro loc touched
        rcases touched with input | table
        · exact .inl (source _ input)
        · apply Or.inr
          apply clearedAll loc
          unfold ProbeWrites
          rw [entry.table]
          exact table
      have middle := finished.scope_past_saves ⟨129, by decide, by decide, aPC⟩ afterData tailReads
      have full : KnownAfter (KnownAfter known first) second = KnownAfter known (first ++ second) := KnownAfter.append
      rw [full] at middle
      exact ⟨initial.append middle,
        (ReadHistory.from_bounds startData source).append (ReadHistory.from_bounds afterData tailReads)⟩


end Snappy.CompressBlock.X86_64
