import SnappyProofs.Uncompress.ARM64Expected
import SnappyProofs.Uncompress.ARM64Output
import SnappyProofs.Uncompress.ARM64Environment
import SnappyProofs.Uncompress.ARM64WrapperGrants
import SnappyProofs.Uncompress.ARM64TraceDescription

namespace Snappy.Uncompress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64 (epilogue epilogue_unchanged_fields StackSaved)
open Snappy.UncompressBlock.ARM64 (ByteView)

def PathBound (s : Invocation) (final : State) (count : Nat) (trace : List Access) : Prop :=
  ActualPath s count trace s.cpu final ∧ final.status = .Running ∧
  FinalABI s final ∧ count ≤ expected.bound s ∧ EnvironmentPreserved s.cpu final ∧ OwnedSequence s [] trace ∧ TraceDescription s count trace

private theorem owned_join {s : Invocation} {head tail : List Access}
    (first : OwnedSequence s [] head) (second : OwnedSequence s [] tail) :
    OwnedSequence s [] (head ++ tail) := by
  apply first.append
  have continued := second.extend (added := head)
  simpa only [List.append_nil, List.nil_append] using continued

private theorem owned_static {s : Invocation} (entry : Entry s) {sites : List Nat}
    (valid : sites.all (fun i => decide (i < Image.arm64Words.length)) = true)
    (canPublish : 34 ∈ sites → 24 ≤ s.capacity) :
    OwnedSequence s [] (nominalTrace s.cpu.pc (callerAddresses s) sites) :=
  nominal_trace_owned entry (fun i found => of_decide_eq_true (List.all_eq_true.mp valid i found)) canPublish

private theorem reader_segment_owned {s : Invocation} {finish : ReaderState} {count : Nat}
    {wrapper : List Access} {reader : List ReaderEvent} (entry : Entry s)
    (transition : ReadTransition s finish count wrapper reader) :
    OwnedSequence s [] (wrapper ++ reader.flatMap readerAccess) := by
  rw [transition.wrapperShape]
  exact owned_join (owned_static entry (by decide +kernel) (by intro none; contradiction))
    (reader_owned entry transition.footprint)

private theorem read_path {s : Invocation} {finish : ReaderState} {count : Nat}
    {wrapper : List Access} {reader : List ReaderEvent} (transition : ReadTransition s finish count wrapper reader) :
    ActualPath s (15 + count) (wrapper ++ reader.flatMap readerAccess) s.cpu finish.cpu := by
  have counted := transition.executed.2.1
  rw [← counted]
  exact (wrapper_path transition.prologue).append (reader_path transition.executed.2.2.2.2)

private theorem reader_keeps_environment {s : Invocation} {finish : ReaderState} {count : Nat}
    {wrapper : List Access} {reader : List ReaderEvent}
    (transition : ReadTransition s finish count wrapper reader) : EnvironmentPreserved s.cpu finish.cpu := by
  have now := reader_result_changes transition.reference
  exact transition.prologue.environment.trans
    (reader_environment transition.abi (fun address =>
      (now.perm address).trans (readerStart_changes.perm address).symm))

private theorem bad_preamble_run {s : Invocation} {finish : ReaderState} {count : Nat}
    {wrapper : List Access} {reader : List ReaderEvent} (entry : Entry s)
    (transition : ReadTransition s finish count wrapper reader) (missing : readerAnswer s = none) :
    ∃ final count trace, PathBound s final count trace ∧ final.readReg64 .x0 = 2#64 ∧
      CellsWithin (frameRegion s) s.cpu.mem final.mem := by
  obtain ⟨dispatch, atReturn, status, image, framed⟩ := bad_header entry transition missing
  let body := afterReader s.cpu.pc finish.cpu
  have stack : body.sp = (frameRegion s).base := returned_stack transition.abi
  have running : body.status = .Running := transition.executed.2.2.1
  have permitted : Snappy.GetUncompressedLength.ARM64.StackReadable body.mem body.sp := by
    intro offset fits
    rw [stack]
    exact framed.readable _ _ (entry.frameRead offset fits)
  obtain ⟨restore, abi⟩ := finish_wrapper_shape entry stack atReturn running image permitted
    (after_reader_saved transition.reference)
  have countBound := transition.bounded
  have bound : 15 + count + (1 + 7) ≤ expected.bound s := by
    change 15 + count + (1 + 7) ≤ 137 + _
    omega
  refine ⟨_, _, _, ⟨(read_path transition).append (wrapper_path (dispatch.append restore)),
    running, abi, bound, (reader_keeps_environment transition).trans (dispatch.append restore).environment,
      owned_join (reader_segment_owned entry transition)
        (owned_static entry (sites := [15, 38, 39, 40, 41, 42, 43, 44]) (by decide +kernel) (by intro none; contradiction)), ?_⟩, status, framed⟩
  rw [transition.wrapperShape]
  exact .badPreamble transition missing

private theorem short_buffer_run {s : Invocation} {finish : ReaderState} {count : Nat}
    {wrapper : List Access} {reader : List ReaderEvent} {declared used : Nat} (entry : Entry s)
    (transition : ReadTransition s finish count wrapper reader) (parsed : readerAnswer s = some (declared, used))
    (capacity : shortOutput s declared) :
    ∃ final count trace, PathBound s final count trace ∧ final.readReg64 .x0 = 1#64 ∧
      CellsWithin (frameRegion s) s.cpu.mem final.mem := by
  obtain ⟨body, guard, pc, status, running, stack, unchanged, image, framed⟩ :=
    fail_checks entry transition parsed capacity
  let sites : List Nat := if s.capacity < 24 then [15,16,17,18,19,37] else [15,16,17,18,19,20,21,37]
  have stepsBound : sites.length ≤ 8 := by unfold sites; split <;> decide
  have saved : StackSaved s.cpu body.mem := by
    rw [unchanged]
    exact after_reader_saved transition.reference
  have permitted : Snappy.GetUncompressedLength.ARM64.StackReadable body.mem body.sp := by
    intro offset fits
    rw [stack]
    exact framed.readable _ _ (entry.frameRead offset fits)
  obtain ⟨restore, abi⟩ := finish_wrapper_shape entry stack pc running image permitted saved
  have countBound := transition.bounded
  have bound : 15 + count + (sites.length + 7) ≤ expected.bound s := by
    change 15 + count + (sites.length + 7) ≤ 137 + _
    omega
  refine ⟨_, _, _, ⟨(read_path transition).append (wrapper_path (guard.append restore)),
    running, abi, by simpa only [List.length_append, List.length_cons, List.length_nil] using bound,
      (reader_keeps_environment transition).trans (guard.append restore).environment,
      owned_join (reader_segment_owned entry transition) (owned_static entry
        (sites := sites ++ [38,39,40,41,42,43,44])
        (by unfold sites; split <;> decide +kernel)
        (by intro mem; unfold sites at mem; split at mem <;> contradiction)), ?_⟩, status, framed⟩
  rw [transition.wrapperShape]
  exact .smallOutput transition parsed capacity

private theorem decoder_run (verified : CalleeProofs) {s : Invocation} {finish : ReaderState} {count : Nat}
    {wrapper : List Access} {reader : List ReaderEvent} {declared used : Nat}
    (entry : Entry s) (transition : ReadTransition s finish count wrapper reader)
    (parsed : readerAnswer s = some (declared, used)) (fits : ¬ shortOutput s declared) :
    ∃ final count trace, PathBound s final count trace ∧ ReferenceAt s final ∧
      ∀ address, ¬ OutputOwnership s address → final.mem.cells address = s.cpu.mem.cells address := by
  let base := s.cpu.pc
  let state := lengthCheck base finish.cpu
  let decoder := calledBlock base state
  obtain ⟨checks, ready⟩ := pass_checks entry transition parsed fits
  obtain ⟨arguments, image⟩ := reaches_block_shape entry ready
  obtain ⟨decoded, n, raw, _, replay, bound, outcome, abi⟩ :=
    invoke_block verified (base := base) (decoder_entry entry parsed ready)
  have blockActual : ActualPath s n raw decoder decoded := block_path replay.1
  let complete := ((read_path transition).append (wrapper_path (checks.append arguments))).append blockActual
  let returned : BlockReturn s state decoded declared used := ⟨ready, decoder_layout ready parsed, outcome, abi⟩
  have checkedBlock := Snappy.UncompressBlock.ARM64.completed_owned_trace
    (decoder_entry entry parsed ready) replay
  have wrapperOwned := owned_static entry (sites := [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30])
    (by decide +kernel) (by intro none; contradiction)
  have calleeOwned := block_owned entry ready.capacity returned.layout rfl checkedBlock
  have allOwned := owned_join (owned_join (reader_segment_owned entry transition) wrapperOwned) calleeOwned

  have result := block_returns_reference entry returned parsed
  have reference : SnappyReference.uncompress s.bytes s.capacity =
      SnappyReference.uncompressBlock (s.bytes.toList.drop used) declared := by
    rw [← through_callees_matches_reference]
    unfold throughCallees
    change SnappyReference.readLength s.bytes.toList = some (declared, used) at parsed
    rw [parsed]
    exact ite_eq_right fits
  have countBound : n ≤ (6 * s.capacity + 500) * s.bytes.size + 11 := by
    rw [returned.layout.outSize, returned.layout.inputSize] at bound
    have countEq : s.bytes.toList.length = s.bytes.size := by
      rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]
    rw [countEq] at bound
    exact Nat.le_trans bound (Nat.add_le_add_right
      (Nat.mul_le_mul (by have capacity := ready.capacity; omega) (Nat.sub_le _ _)) _)
  have readerBound := transition.bounded
  have expense : 15 + count + (7 + 9) + n + (6 + 7) ≤ expected.bound s := by
    change 15 + count + (7 + 9) + n + (6 + 7) ≤ 137 + _
    omega
  have saved := block_keeps_saved entry returned (after_reader_saved transition.reference)
  have frame := block_return_sp returned
  have running := outcome.2.1
  have oldCapacity := decoder_keeps_capacity entry returned
  have keptEnvironment := (reader_keeps_environment transition).trans
    (((checks.append arguments).environment).trans (decoder_environment abi outcome))
  cases block : SnappyReference.uncompressBlock (s.bytes.toList.drop used) declared with
  | error failure =>
    rw [block] at result
    let body := decoderDispatch base decoded
    have bodyPC : body.pc = restoreEntry base := by
      have status : decoded.readReg64 .x0 = 2#64 := result
      simp [body, decoderDispatch, State.setPC, status]
    have image := block_preserves_wrapper entry returned image
    have dispatch := decoder_dispatch_shape (view := callerAddresses s) image running (block_return_pc returned)
    have readable := block_preserves_stack_read entry returned
    obtain ⟨restore, keeps⟩ := finish_wrapper_shape (body := body) entry frame bodyPC running image readable saved
    have finalResult : ReferenceAt s (epilogue body) := by
      unfold ReferenceAt
      rw [reference, block]
      refine ⟨oldCapacity, ?_⟩
      have status : (epilogue body).readReg64 .x0 = 2 := result
      have err : failure = .corrupt := by
        unfold SnappyReference.uncompressBlock at block
        cases call : EthLib.Networking.Snappy.decompressElements declared (s.bytes.toList.drop used)
            ByteArray.empty (s.bytes.toList.drop used).length with
        | error reason =>
          simp only [call, Except.mapError, bind, Except.bind] at block
          exact (Except.error.inj block).symm
        | ok out =>
          simp only [call, Except.mapError, bind, Except.bind] at block
          split at block
          · cases block
          · exact (Except.error.inj block).symm
      rw [err]
      exact status
    refine ⟨_, _, _, ⟨complete.append (wrapper_path (dispatch.append restore)), running, keeps, by change 15 + count + 16 + n + 8 ≤ expected.bound s; omega,
      keptEnvironment.trans (dispatch.append restore).environment,
      owned_join allOwned (owned_static entry (sites := [31,38,39,40,41,42,43,44])
        (by decide +kernel) (by intro none; contradiction)), ?_⟩,
      finalResult, fun addr outside => block_writes_inside entry returned outside⟩
    rw [transition.wrapperShape]
    exact .decoder transition parsed ready replay (ok := false) (by rw [block]; rfl)
  | ok bytes =>
    rw [block] at result
    have bytesLen := block_result_length block
    have success : decoded.readReg64 .x0 = 0#64 := result.1
    obtain ⟨publication, loaded, published, memory⟩ := publish_block_shape entry returned success image
    let body := countResult base (decoderDispatch base decoded)
    have exactMem : body.mem = PublishedMemory s decoded.mem declared := memory
    have bodyPC : body.pc = restoreEntry base := (count_result_registers _ _).1
    have bodyFrame : body.sp = (frameRegion s).base := frame
    have bodyRun : body.status = .Running := running
    have restoredReadable : Snappy.GetUncompressedLength.ARM64.StackReadable body.mem body.sp := by
      change Snappy.GetUncompressedLength.ARM64.StackReadable body.mem decoded.sp
      rw [exactMem]
      exact publish_keeps_reads (declared := declared) (block_preserves_stack_read entry returned)
    have restoredSaved : StackSaved s.cpu body.mem := by
      rw [exactMem]
      exact publish_keeps_saved entry ready.capacity saved
    obtain ⟨restore, keeps⟩ := finish_wrapper_shape entry bodyFrame bodyPC bodyRun loaded restoredReadable restoredSaved
    have finalResult : ReferenceAt s (epilogue body) := by
      unfold ReferenceAt
      rw [reference, block]
      rw [(epilogue_unchanged_fields body).1, (epilogue_unchanged_fields body).2.2.1]
      obtain ⟨ok, offset, length⟩ := published
      refine ⟨?_, ok, offset, ?_, ?_⟩
      · rw [exactMem, published_keeps_capacity entry ready.capacity, oldCapacity]
      · rw [bytesLen]
        exact length
      · rw [exactMem]
        exact payload_published entry ready.capacity bytesLen result.2
    refine ⟨_, _, _, ⟨complete.append (wrapper_path (publication.append restore)), bodyRun, keeps,
      expense, keptEnvironment.trans (publication.append restore).environment,
      owned_join allOwned (owned_static entry (sites := [31,32,33,34,35,36,38,39,40,41,42,43,44])
        (by decide +kernel) (fun _ => by have capacity := ready.capacity; omega)), ?_⟩, finalResult, ?_⟩
    · rw [transition.wrapperShape]
      exact .decoder transition parsed ready replay (ok := true) (by rw [block]; rfl)
    · intro address outside
      change body.mem.cells address = _
      rw [exactMem, publish_keeps_other_cells entry ready.capacity (fun written => outside (.inr written))]
      exact block_writes_inside entry returned outside

theorem complete_execution (verified : CalleeProofs) {s : Invocation} (entry : Entry s) :
    ∃ final count trace, PathBound s final count trace ∧ ReferenceAt s final ∧
      ∀ address, ¬ OutputOwnership s address → final.mem.cells address = s.cpu.mem.cells address := by
  obtain ⟨finish, count, wrapper, reader, transition⟩ := start_with_reader verified entry
  cases answer : readerAnswer s with
  | none =>
    obtain ⟨final, steps, events, run, status, frame⟩ := bad_preamble_run entry transition answer
    have ref : SnappyReference.uncompress s.bytes s.capacity = .error .corrupt := by
      rw [← through_callees_matches_reference]
      exact (show throughCallees s.bytes s.capacity = .error .corrupt from by
        unfold throughCallees
        rw [show SnappyReference.readLength s.bytes.toList = none from answer])
    refine ⟨final, steps, events, run, ?_, fun addr outside => frame.cells addr (fun stack => outside (.inl stack))⟩
    unfold ReferenceAt
    rw [ref]
    have word := frame.outside_word (other := outputRegion s) (offset := 0)
      (entry.valid _ (by simp)) (entry.valid _ (by simp)) (entry.stackSeparate _ (by simp))
      (by exact entry.physicalOutputAtLeastWord)
    exact ⟨by simpa [outputRegion] using word, status⟩
  | some result =>
    obtain ⟨declared, used⟩ := result
    by_cases missing : shortOutput s declared
    · obtain ⟨final, steps, events, run, status, frame⟩ := short_buffer_run entry transition answer missing
      have ref : SnappyReference.uncompress s.bytes s.capacity = .error .bufferTooSmall := by
        rw [← through_callees_matches_reference]
        unfold throughCallees
        rw [show SnappyReference.readLength s.bytes.toList = some (declared, used) from answer]
        exact ite_eq_left missing
      refine ⟨final, steps, events, run, ?_, fun addr outside => frame.cells addr (fun stack => outside (.inl stack))⟩
      unfold ReferenceAt
      rw [ref]
      have word := frame.outside_word (other := outputRegion s) (offset := 0)
        (entry.valid _ (by simp)) (entry.valid _ (by simp)) (entry.stackSeparate _ (by simp))
        (by exact entry.physicalOutputAtLeastWord)
      exact ⟨by simpa [outputRegion] using word, status⟩
    · exact decoder_run verified entry transition answer missing

end Snappy.Uncompress.ARM64
