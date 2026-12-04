import SnappyProofs.CompressBlock.X86_64Expected
import SnappyProofs.CompressBlock.X86_64Call
import SnappyProofs.CompressBlock.X86_64DataTrace

namespace Snappy.CompressBlock.X86_64

open X86

theorem call_terminates (s : CallState) (entry : OwnedEntry s) :
    ∃ t steps trace, runs s t steps trace := by
  obtain ⟨t, _, steps, trace, run, _⟩ := compress_block_call entry.machine
  exact ⟨{ s with cpu := t }, steps, trace, ⟨rfl, rfl, rfl, rfl, rfl⟩, run⟩

theorem call_obligations {s t : CallState} {steps : Nat} {trace : List Access}
    (entry : OwnedEntry s) (retired : runs s t steps trace) :
    steps ≤ callRetirementBound s.length ∧ reference s t ∧ abi s t ∧ effects s t ∧
    (∃ n ≤ SnappyReference.blockBound s.length,
      t.cpu.mem.readSize .q s.cursor = s.output + BitVec.ofNat 64 n ∧
      ∀ loc, (¬ContainsByte s.output n loc) → ¬(tableExtent s.cpu).contains loc →
        ¬(cursorExtent s.cpu).contains loc → ¬(stackExtent s.cpu).contains loc →
        t.cpu.mem.read loc = s.cpu.mem.read loc) := by
  obtain ⟨final, bytes, n, observed, constructed, cost, runtime, status, preserved,
    encoded, contents, cursor, outside, _data, _history, _scope⟩ := compress_block_call entry.machine
  obtain ⟨rfl, rfl, rfl⟩ := retired.2.deterministic constructed
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [entry.length] using cost
  · exact ⟨runtime, status, bytes, encoded, by simpa only [entry.output] using contents,
      by simpa only [entry.cursor, entry.output] using cursor⟩
  · exact ⟨preserved.returned, preserved.stack, preserved.rbx, preserved.rbp, preserved.r12,
      preserved.r13, preserved.r14, preserved.r15⟩
  · exact ⟨preserved.environment, retired.1.2.1.symm⟩
  · refine ⟨bytes.size, ?_, by simpa only [entry.output, entry.cursor] using cursor, ?_⟩
    · have bound := encoded.1
      rw [callInput, inputView_size, ← entry.length] at bound
      exact bound
    · intro loc output table published stack
      apply outside loc
      exact ⟨by simpa only [entry.output] using output, table, published, stack⟩

theorem call_accesses {s t : CallState} {steps : Nat} {trace : List Access}
    (entry : OwnedEntry s) (retired : runs s t steps trace)
    (addressed : DataTrace (readExtent s) (writeExtent s) trace) :
    ∀ access ∈ trace, access.allowed s := by
  intro access event
  cases access with
  | retire => trivial
  | fetch address width =>
    intro i hi
    have within := retired.2.fetch_extent event i hi
    exact ⟨within, entry.machine.grants.2.2 _ within⟩
  | read _ _ =>
    intro i hi
    have within := addressed _ event i hi
    obtain ⟨range, used, contains⟩ := within
    exact ⟨⟨range, used, contains⟩, entry.machine.grants.1 range used _ contains⟩
  | write _ _ =>
    intro i hi
    have within := addressed _ event i hi
    obtain ⟨range, used, contains⟩ := within
    exact ⟨⟨range, used, contains⟩, entry.machine.grants.2.1 range used _ contains⟩

/-- All dynamic accesses stay in the caller grants for the actual returned invocation. -/
private theorem Access.allowed_touches {start : CallState} {access : Access} {loc : Val}
    (allowed : access.allowed start) (touches : access.touches loc) : MayObserve start loc := by
  cases access with
  | fetch _ _ =>
    obtain ⟨i, inside, rfl⟩ := touches
    exact .inr (.inl ((allowed _ inside).1))
  | read _ _ =>
    obtain ⟨i, inside, rfl⟩ := touches
    exact .inl ((allowed _ inside).1)
  | write _ _ =>
    obtain ⟨i, inside, rfl⟩ := touches
    exact .inr (.inr ((allowed _ inside).1))
  | retire _ => exact touches.elim

private theorem allowed_write {start : CallState} {address loc : Val} {width : Nat}
    (allowed : (Access.write address width).allowed start) (inside : ContainsByte address width loc) :
    writeExtent start loc := by
  obtain ⟨i, lane, rfl⟩ := inside
  exact (allowed _ lane).1

private theorem completed_accesses {s t : CallState} {steps : Nat} {trace : List Access}
    (entry : OwnedEntry s) (retired : runs s t steps trace) :
    ReadHistory (InitialKnown s.cpu) trace ∧ ∀ access ∈ trace, access.allowed s := by
  obtain ⟨t', _, n, events, run, _, _, _, _, _, _, _, _, safe, history, _scope⟩ := compress_block_call entry.machine
  obtain ⟨rfl, rfl, rfl⟩ := retired.2.deterministic run
  exact ⟨history, call_accesses entry retired safe⟩

private theorem completed_no_conflict {s peer : CallState} {trace other : List Access}
    (left : ∀ access ∈ trace, access.allowed s)
    (right : ∀ access ∈ other, access.allowed peer)
    (apart : Compatible s peer) : NoConflict trace other := by
  intro address width loc lane
  refine ⟨?_, ?_⟩
  · intro written access observed touched
    exact (apart loc).1 (allowed_write (left _ written) lane) (Access.allowed_touches (right _ observed) touched)
  · intro written access observed touched
    exact (apart loc).2 (allowed_write (right _ written) lane) (Access.allowed_touches (left _ observed) touched)

theorem call_chronological {s t : CallState} {steps : Nat} {trace : List Access}
    (entry : OwnedEntry s) (retired : runs s t steps trace) : ReadHistory (InitialKnown s.cpu) trace :=
  (completed_accesses entry retired).1

theorem call_concurrent {s t : CallState} {steps : Nat} {trace : List Access}
    (entry : OwnedEntry s) (retired : runs s t steps trace) : ConcurrentFootprint s trace := by
  intro peer peerFinal _ _ peerEntry peerRun compatible
  exact completed_no_conflict (completed_accesses entry retired).2
    (completed_accesses peerEntry peerRun).2 compatible

theorem call_footprint {s t : CallState} {steps : Nat} {trace : List Access}
    (entry : OwnedEntry s) (retired : runs s t steps trace) : footprint s t trace := by
  obtain ⟨history, accesses⟩ := completed_accesses entry retired
  exact ⟨accesses, history, call_concurrent entry retired, (call_obligations entry retired).2.2.2.2⟩

theorem call_correct {s t : CallState} {steps : Nat} {trace : List Access}
    (entry : OwnedEntry s) (retired : runs s t steps trace) :
    steps ≤ contract.bound s ∧ reference s t ∧ footprint s t trace ∧ abi s t ∧ effects s t := by
  obtain ⟨cost, reference, abi, effects, _⟩ := call_obligations entry retired
  exact ⟨cost, reference, call_footprint entry retired, abi, effects⟩


end Snappy.CompressBlock.X86_64
