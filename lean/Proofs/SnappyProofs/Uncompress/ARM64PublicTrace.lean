import SnappyProofs.Uncompress.ARM64Postcondition
import SnappyProofs.Uncompress.ARM64PublicRegisters

namespace Snappy.Uncompress.ARM64

open Arm64

private theorem wrapper_observations_equal {l r : Invocation} (same : PublicEq l r) (sites : List Nat) :
    wrapperObservations l sites = wrapperObservations r sites := by
  unfold wrapperObservations
  rw [same.code, public_addresses same]

private theorem starts_equal (verified : CalleeProofs) {l r : Invocation} {lf rf : ReaderState} {lc rc : Nat}
    {lw rw : List Access} {lr rr : List ReaderEvent}
    (le : Entry l) (re : Entry r) (same : PublicEq l r)
    (left : ReadTransition l lf lc lw lr) (right : ReadTransition r rf rc rw rr) :
    lc = rc ∧ startingTrace l lr = startingTrace r rr := by
  obtain ⟨count, trace⟩ := public_reader_run verified le re same left right
  exact ⟨count, by unfold startingTrace; rw [wrapper_observations_equal same, trace]⟩

private theorem block_success_equal {l r : Invocation} {declared used : Nat}
    (same : PublicEq l r) (left : readerAnswer l = some (declared, used))
    (right : readerAnswer r = some (declared, used))
    (lcap : 24 + declared ≤ l.capacity) (rcap : 24 + declared ≤ r.capacity) :
    (SnappyReference.uncompressBlock (l.bytes.toList.drop used) declared).toOption.isSome =
      (SnappyReference.uncompressBlock (r.bytes.toList.drop used) declared).toOption.isSome := by
  have metadata := same.metadata
  unfold blockMetadata at metadata
  simp only [left, right, ite_eq_right (Nat.not_lt.mpr lcap), ite_eq_right (Nat.not_lt.mpr rcap)] at metadata
  exact block_success_public (by rw [List.length_drop, List.length_drop, public_reader_length same]) metadata

private theorem blocks_equal (verified : CalleeProofs) {l r : Invocation} {lf rf : ReaderState} {leftFinal rightFinal : State}
    {lc rc ln rn : Nat} {lw rw leftTrace rightTrace : List Access} {lr rr : List ReaderEvent}
    {declared used : Nat} (le : Entry l) (re : Entry r) (same : PublicEq l r)
    (left : ReadTransition l lf lc lw lr) (right : ReadTransition r rf rc rw rr)
    (lp : readerAnswer l = some (declared, used)) (rp : readerAnswer r = some (declared, used))
    (lready : DecodeReady l (lengthCheck l.cpu.pc lf.cpu) declared used)
    (rready : DecodeReady r (lengthCheck r.cpu.pc rf.cpu) declared used)
    (lrun : Snappy.UncompressBlock.ARM64.CompletedRun (calledBlock l.cpu.pc (lengthCheck l.cpu.pc lf.cpu))
      leftFinal ln leftTrace)
    (rrun : Snappy.UncompressBlock.ARM64.CompletedRun (calledBlock r.cpu.pc (lengthCheck r.cpu.pc rf.cpu))
      rightFinal rn rightTrace) :
    ln = rn ∧ leftTrace = rightTrace := by
  have leftEntry := decoder_entry le lp lready
  have rightEntry := decoder_entry re rp rready
  have view := public_decoder_call le re same left right lp rp lready rready
  obtain ⟨_, first⟩ := scratch_trace leftEntry lrun
  obtain ⟨_, second⟩ := scratch_trace rightEntry rrun
  exact verified.decoder.publicTrace
    (scratch_entry leftEntry) (scratch_entry rightEntry) view first second

set_option maxHeartbeats 5000000 in
theorem public_description (verified : CalleeProofs) {l r : Invocation} {ln rn : Nat} {lt rt : List Access}
    (le : Entry l) (re : Entry r) (same : PublicEq l r)
    (left : TraceDescription l ln lt) (right : TraceDescription r rn rt) :
    ln = rn ∧ lt = rt := by
  have answers := public_reader_answer same
  cases left with
  | badPreamble run parsed =>
    rw [parsed] at answers
    cases right with
    | badPreamble next _ =>
      obtain ⟨count, trace⟩ := starts_equal verified le re same run next
      exact ⟨by rw [count], by rw [trace, wrapper_observations_equal same]⟩
    | smallOutput _ result _ => rw [result] at answers; cases answers
    | decoder _ result _ _ _ => rw [result] at answers; cases answers
  | @smallOutput reader readerSteps wrapper trace declared used run parsed short =>
    rw [parsed] at answers
    cases right with
    | badPreamble _ result => rw [result] at answers; cases answers
    | @smallOutput nextReader nextSteps otherWrapper otherTrace ld lu next result _ =>
      obtain ⟨count, traceEq⟩ := starts_equal verified le re same run next
      constructor
      · rw [count, same.capacity]
      · rw [traceEq, same.capacity, wrapper_observations_equal same]
    | @decoder nextReader nextSteps otherWrapper otherTrace ld lu _ _ _ _ next result ready _ _ =>
      rw [result] at answers
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj answers)
      have sufficient := ready.capacity
      unfold shortOutput at short
      rw [same.capacity] at short
      omega
  | @decoder reader readerSteps wrapper trace declared used _ _ _ accepted run parsed ready dec status =>
    rw [parsed] at answers
    cases right with
    | badPreamble _ result => rw [result] at answers; cases answers
    | @smallOutput nextReader nextSteps otherWrapper otherTrace ld lu next result short =>
      rw [result] at answers
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj answers)
      have sufficient := ready.capacity
      unfold shortOutput at short
      rw [← same.capacity] at short
      omega
    | @decoder nextReader nextSteps otherWrapper otherTrace rd ru _ _ _ otherOk next result otherReady otherDec otherStatus =>
      rw [result] at answers
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj answers)
      obtain ⟨count, traceEq⟩ := starts_equal verified le re same run next
      obtain ⟨blockCount, blockTrace⟩ := blocks_equal verified le re same run next parsed result ready otherReady dec otherDec
      have ok := status.trans ((block_success_equal same parsed result ready.capacity otherReady.capacity).trans otherStatus.symm)
      constructor
      · rw [count, blockCount, ok]
      · rw [traceEq, blockTrace, ok, wrapper_observations_equal same, wrapper_observations_equal same]

theorem completed_public_trace (verified : CalleeProofs) {l r lf rf : Invocation} {ln rn : Nat} {lt rt : List Access}
    (le : Entry l) (re : Entry r) (same : PublicEq l r)
    (left : Runs l lf ln lt) (right : Runs r rf rn rt) :
    ln = rn ∧ lt = rt :=
  public_description verified le re same (completed_trace verified le left) (completed_trace verified re right)

end Snappy.Uncompress.ARM64
