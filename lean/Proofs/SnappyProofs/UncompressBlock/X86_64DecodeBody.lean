import SnappyProofs.UncompressBlock.X86_64CopyElement
import SnappyProofs.UncompressBlock.X86_64Finish
import SnappyProofs.UncompressBlock.X86_64PreludeState

namespace Snappy.UncompressBlock.X86_64

open X86
open EthLib.Networking.Snappy

def streamTag (initial : Cpu) (consumed : Nat) : UInt8 :=
  UInt8.ofBitVec (initial.mem.read (sourceBase initial + BitVec.ofNat 64 consumed))

def decodeSuffix (initial : Cpu) (consumed : Nat) (produced : ByteArray) (fuel : Nat) : Option ByteArray :=
  (decompressElements (outputSize initial) ((sourceBytes initial).drop consumed) produced fuel).toOption

private theorem observed_tag (declared produced : Nat) (tag : UInt8) (rest : List UInt8) :
    (observeHeader declared produced tag rest).tag = tag := by
  dsimp only [observeHeader]
  repeat' split
  all_goals rfl

def metadataTape (metadata : List HeaderObservation) : List Nat :=
  metadata.flatMap fun header => header.tag.toNat :: header.fields

def sourceMetadata (initial : Cpu) (consumed produced fuel : Nat) : List Nat :=
  metadataTape (encodingMetadata (outputSize initial) ((sourceBytes initial).drop consumed) produced fuel)

def finishDecode (initial : Cpu) (decoded : Option ByteArray) : Option ByteArray :=
  decoded.filter fun output => output.size = outputSize initial

def BodyResult (initial final : Cpu) (result : Option ByteArray) : Prop :=
  match result with
  | none => AtRefusal initial final
  | some output => final.rip = initial.rip + 376#64 ∧ final.ms = none ∧
      CellsUnchangedOutsideOutput initial final ∧ ByteView final.mem (outputBase initial) output ∧
      final.regs.rsp = initial.regs.rsp ∧ final.regs.r9 = outputBase initial ∧
      final.regs.r10 = outputBase initial + BitVec.ofNat 64 (outputSize initial)

theorem source_length (initial : Cpu) : (sourceBytes initial).length = sourceSize initial := by
  simp [sourceBytes]

private theorem source_tag_cons {initial : Cpu} {consumed : Nat} (available : consumed < sourceSize initial) :
    (sourceBytes initial).drop consumed =
      streamTag initial consumed :: (sourceBytes initial).drop (consumed + 1) := by
  have valid : consumed < (sourceBytes initial).length := by rwa [source_length]
  rw [List.drop_eq_getElem_cons valid]
  simp [sourceBytes, streamTag, List.getElem_map, List.getElem_range]

private theorem decode_end {initial : Cpu} {consumed fuel : Nat} {produced : ByteArray}
    (exhausted : consumed = sourceSize initial) : decodeSuffix initial consumed produced fuel = some produced := by
  have empty : (sourceBytes initial).drop consumed = [] := List.drop_eq_nil_of_le (by simp [source_length, exhausted])
  simp [decodeSuffix, empty, decompressElements, Except.toOption]

theorem replay_one_element {initial : CallState} {current : Cpu} {consumed : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (loop : LoopEntry initial.cpu current consumed produced)
    (available : consumed < sourceSize initial.cpu) :
    ∃ final trace, trace.length ≤ 8 * elementBytes
        (relativeElement (outputSize initial.cpu) (streamTag initial.cpu consumed)
          ((sourceBytes initial.cpu).drop (consumed + 1)) produced) + 556 ∧
      Traced initial.cpu.rip trace current final ∧ ScopedReads initial.cpu (writesSince initial.cpu current) trace ∧
      metadataTrace initial.cpu trace = (streamTag initial.cpu consumed).toNat ::
        (observeHeader (outputSize initial.cpu) produced.size (streamTag initial.cpu consumed)
          ((sourceBytes initial.cpu).drop (consumed + 1))).fields ∧
      ElementOutcome initial.cpu final (consumed + 1)
      (relativeElement (outputSize initial.cpu) (streamTag initial.cpu consumed)
        ((sourceBytes initial.cpu).drop (consumed + 1)) produced) := by
  obtain ⟨tagged, first, firstLen, tagTrace, tagScope, tagMetadata, pc, value, position⟩ := Position.after_tag entry loop available
  let tag := streamTag initial.cpu consumed
  have taggedValue : tagged.regs.rax = tag.toBitVec.zeroExtend 64 := value
  change tagged.rip = initial.cpu.rip + (if tag.toNat % 4 = 0 then 46#64 else 189#64) at pc
  by_cases literal : tag.toNat % 4 = 0
  · rw [ite_eq_left literal] at pc
    obtain ⟨final, second, bound, body, elementScope, elementMetadata, outcome⟩ := replay_literal_element entry position tag literal pc taggedValue
    unfold tag at bound
    exact ⟨final, first ++ second, by rw [List.length_append]; omega, tagTrace.append body, scopes_append loop.outside tagTrace (tagScope _) elementScope,
      by rw [metadataTrace_append, tagMetadata, elementMetadata]; rfl, outcome⟩
  · rw [ite_eq_right literal] at pc
    obtain ⟨final, second, bound, body, elementScope, elementMetadata, outcome⟩ := replay_copy_element entry position tag literal pc taggedValue
    exact ⟨final, first ++ second, by rw [List.length_append]; omega, tagTrace.append body, scopes_append loop.outside tagTrace (tagScope _) elementScope,
      by rw [metadataTrace_append, tagMetadata, elementMetadata]; rfl, outcome⟩

private theorem replay_end_check {initial : CallState} {current : Cpu} {consumed : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (loop : LoopEntry initial.cpu current consumed produced)
    (exhausted : consumed = sourceSize initial.cpu) :
    ∃ final trace, trace.length = 4 ∧ Traced initial.cpu.rip trace current final ∧ ReadFree trace ∧
      BodyResult initial.cpu final (finishDecode initial.cpu (some produced)) := by
  have position := position_of_loop loop
  obtain ⟨ended, first, firstLen, ran, endReadOnly, endPC, regs, memory, live⟩ :=
    replay_end_of_input entry loop (position.image entry) exhausted
  have endedPosition : Position initial.cpu ended consumed produced := by
    apply position.relocate memory live <;> rw [regs]
  obtain ⟨final, second, secondLen, compared, secondFree, checked, finalRegs, finalMem, finalLive⟩ :=
    replay_check_output entry endPC (endedPosition.image entry) live
  have finalPosition : Position initial.cpu final consumed produced := by
    apply endedPosition.relocate finalMem finalLive <;> rw [finalRegs]
  have full : ended.regs.r11 = ended.regs.r10 ↔ produced.size = outputSize initial.cpu := by
    rw [endedPosition.outputCursor, endedPosition.outputEnd]
    constructor
    · intro equal
      have words := BitVec.add_right_inj (outputBase initial.cpu) |>.mp equal
      have bounds := entry.outputEnd
      have writtenFits := loop.outputWithin
      have nat := congrArg BitVec.toNat words
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : produced.size < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : outputSize initial.cpu < 2 ^ 64)] using nat
    · intro equal
      rw [equal]
  rw [show (if ended.regs.r11 = ended.regs.r10 then 376#64 else 379#64) =
      (if produced.size = outputSize initial.cpu then 376#64 else 379#64) by simp [full]] at checked
  refine ⟨final, first ++ second, by simp [firstLen, secondLen], ran.append compared, endReadOnly.append secondFree, ?_⟩
  by_cases sameSize : produced.size = outputSize initial.cpu
  · simp only [finishDecode, Option.filter_some, sameSize, decide_true, ite_true, BodyResult]
    exact ⟨by simpa [sameSize] using checked, finalLive, finalPosition.outside, finalPosition.outputPrefix, finalPosition.stack,
      finalPosition.outputStart, finalPosition.outputEnd⟩
  · simp only [finishDecode, Option.filter_some, sameSize, decide_false, Bool.false_eq_true, ite_false, BodyResult]
    exact ⟨by simpa [sameSize] using checked, finalLive, finalPosition.outside, finalPosition.stack⟩

theorem replay_decode_suffix {initial : CallState} (entry : CallEntry initial) (fuel : Nat)
    {current : Cpu} {consumed : Nat} {produced : ByteArray}
    (loop : LoopEntry initial.cpu current consumed produced) (measure : sourceSize initial.cpu - consumed ≤ fuel) :
    ∃ final trace, trace.length ≤ 556 * (sourceSize initial.cpu - consumed) + 4 ∧ Traced initial.cpu.rip trace current final ∧
      ScopedReads initial.cpu (writesSince initial.cpu current) trace ∧
      metadataTrace initial.cpu trace = sourceMetadata initial.cpu consumed produced.size fuel ∧
      BodyResult initial.cpu final (finishDecode initial.cpu (decodeSuffix initial.cpu consumed produced fuel)) := by
  induction fuel generalizing current consumed produced with
  | zero =>
    have within := loop.sourceWithin
    have exhausted : consumed = sourceSize initial.cpu := by omega
    rw [decode_end exhausted]
    obtain ⟨final, trace, count, path, free, outcome⟩ := replay_end_check entry loop exhausted
    exact ⟨final, trace, by omega, path, free.scopedReads _,
      by simp [free.metadata_none, sourceMetadata, encodingMetadata, metadataTape], outcome⟩
  | succ fuel ih =>
    have within := loop.sourceWithin
    by_cases exhausted : consumed = sourceSize initial.cpu
    · rw [decode_end exhausted]
      obtain ⟨final, trace, count, path, free, outcome⟩ := replay_end_check entry loop exhausted
      have empty : (sourceBytes initial.cpu).drop consumed = [] :=
        List.drop_eq_nil_of_le (by simp [source_length, exhausted])
      exact ⟨final, trace, by omega, path, free.scopedReads _,
        by simp [free.metadata_none, sourceMetadata, empty, encodingMetadata, metadataTape], outcome⟩
    · have available : consumed < sourceSize initial.cpu := by omega
      obtain ⟨next, first, firstBound, replay, firstScope, firstMetadata, outcome⟩ := replay_one_element entry loop available
      unfold decodeSuffix
      rw [source_tag_cons available, decompressElements_first]
      cases action : relativeElement (outputSize initial.cpu) (streamTag initial.cpu consumed)
          ((sourceBytes initial.cpu).drop (consumed + 1)) produced with
      | none =>
        have finished := observeHeader_matches (outputSize initial.cpu) produced
          (streamTag initial.cpu consumed) ((sourceBytes initial.cpu).drop (consumed + 1))
        rw [action] at finished
        rw [action] at firstBound outcome
        change first.length ≤ 556 at firstBound
        exact ⟨next, first, by omega, replay, firstScope, by
          rw [firstMetadata, sourceMetadata, source_tag_cons available, encodingMetadata]
          simp [metadataTape, ← finished, observed_tag], outcome⟩
      | some result =>
        obtain ⟨height, output⟩ := result
        have observed := observeHeader_matches (outputSize initial.cpu) produced
          (streamTag initial.cpu consumed) ((sourceBytes initial.cpu).drop (consumed + 1))
        rw [action] at observed
        rw [action] at firstBound outcome
        change LoopEntry initial.cpu next (consumed + 1 + height) output at outcome
        obtain ⟨final, rest, restBound, tail, restScope, restMetadata, expected⟩ := ih outcome (by omega)
        refine ⟨final, first ++ rest, ?_, replay.append tail, scopes_append loop.outside replay firstScope restScope, ?_, ?_⟩
        · rw [List.length_append]
          simp only [elementBytes, Option.map_some, Option.getD_some] at firstBound
          have inside := outcome.sourceWithin
          omega
        · rw [metadataTrace_append, firstMetadata, restMetadata]
          unfold sourceMetadata
          rw [source_tag_cons available, encodingMetadata]
          simp only [metadataTape, List.flatMap_cons, ← observed, Option.map_some, List.cons_append, observed_tag]
          rw [List.drop_drop]
        · unfold decodeSuffix at expected
          simpa only [Option.bind_some, List.drop_drop, Nat.add_comm height (consumed + 1)] using expected

theorem replay_decode_body {initial : CallState} (entry : CallEntry initial) :
    ∃ final trace, trace.length ≤ 556 * sourceSize initial.cpu + 11 ∧ Traced initial.cpu.rip trace initial.cpu final ∧
      ScopedReads initial.cpu [] trace ∧
      metadataTrace initial.cpu trace = sourceMetadata initial.cpu 0 0 (sourceSize initial.cpu) ∧
      BodyResult initial.cpu final (reference initial.cpu).toOption := by
  obtain ⟨first, firstLen, prelude, preludeScope, preludeMetadata⟩ := replay_prelude entry
  obtain ⟨final, rest, bound, replay, restScope, restMetadata, outcome⟩ := replay_decode_suffix entry (sourceSize initial.cpu)
    (prelude_initializes_loop entry) (by omega)
  have expected : finishDecode initial.cpu (decodeSuffix initial.cpu 0 ByteArray.empty (sourceSize initial.cpu)) =
      (reference initial.cpu).toOption := by
    unfold finishDecode decodeSuffix reference SnappyReference.uncompressBlock
    rw [source_length]
    simp only [List.drop_zero]
    cases ran : decompressElements (outputSize initial.cpu) (sourceBytes initial.cpu) ByteArray.empty
        (sourceSize initial.cpu) with
    | error error => rfl
    | ok bytes =>
      change Option.filter (fun output => decide (output.size = outputSize initial.cpu)) (some bytes) =
        (if (bytes.size == outputSize initial.cpu) = true then Except.ok bytes
         else Except.error SnappyReference.Refusal.corrupt).toOption
      by_cases exactSize : bytes.size = outputSize initial.cpu <;>
        simp [Option.filter_some, Except.toOption, exactSize]
  rw [expected] at outcome
  have scope := scopes_append (CellsUnchangedOutsideOutput.of_memory (initial := initial.cpu) rfl)
    prelude (preludeScope _) restScope
  have noWrites : writesSince initial.cpu initial.cpu = [] := by simp [writesSince]
  rw [noWrites] at scope
  exact ⟨final, first ++ rest, by rw [List.length_append, firstLen]; omega, prelude.append replay, scope,
    by simp [metadataTrace_append, preludeMetadata, restMetadata], outcome⟩

end Snappy.UncompressBlock.X86_64
