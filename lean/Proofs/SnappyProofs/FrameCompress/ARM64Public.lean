import SnappyProofs.FrameCompress.ARM64PublicLoop
import SnappyProofs.FrameCompress.ARM64PublicRefusal
import SnappyProofs.FrameCompress.ARM64AccessAudit

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access)
open EthLib.Networking.Snappy (streamIdentifier)

private theorem count_append (left right : List Access) :
    fetchCount (left ++ right) = fetchCount left + fetchCount right := by
  simp [fetchCount, List.countP_append]

private theorem retirement_count {base : Addr} {before after : State} {events : List Access}
    (step : Retired base before after events) : fetchCount events = 1 := by
  obtain ⟨op, _, _, _, rfl⟩ := step
  cases op <;> rfl

private theorem CompleteTrace.stepsFromEvents {base stop : Addr} {before after : State} {n : Nat}
    {events : List Access} (run : CompleteTrace base stop before after n events) : fetchCount events = n := by
  induction run with
  | returned _ step => exact retirement_count step
  | more _ step _ suffix => rw [count_append, retirement_count step, suffix, Nat.add_comm]

private theorem Published.body {s : Invocation} {finish : State} {stream : List UInt8}
    (entry : Entry s) (written : Published s finish stream) :
    bodySize (withCpu s finish) = stream.length ∧ bodyBytes (withCpu s finish) = stream := by
  have nonwrapping := Nat.lt_of_le_of_lt written.extent (frame_bound_fits entry.input_size)
  have size : bodySize (withCpu s finish) = stream.length := by
    change (finish.mem.read64 (targetOffset s.place 16)).toNat = stream.length
    rw [written.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nonwrapping]
  refine ⟨size, List.ext_getElem (by simpa [bodyBytes] using size) ?_⟩
  intro i within fits
  apply UInt8.eq_iff_toBitVec_eq.mpr
  simp only [bodyBytes, List.getElem_ofFn]
  change (UInt8.ofBitVec (finish.mem.read8
    (s.place.target.base + 24#64 + BitVec.ofNat 64 i))).toBitVec = stream[i].toBitVec
  rw [UInt8.toBitVec_ofBitVec]
  have address : s.place.target.base + 24#64 + BitVec.ofNat 64 i = targetOffset s.place (24 + i) := by
    rw [targetOffset, BitVec.ofNat_add, BitVec.add_assoc]
  rw [address]
  exact written.bytes i fits

private theorem InvocationObservation.public {s t : Invocation} {finishA finishB : State} {xs ys : List Access}
    (left : CallEntry s) (right : CallEntry t) (same : publicEq s t)
    (a : InvocationObservation s finishA xs) (b : InvocationObservation t finishB ys) :
    xs = ys ∧ sameOutcome (withCpu s finishA) (withCpu t finishB) := by
  cases a with
  | refused small statusA =>
    cases b with
    | refused _ statusB =>
      refine ⟨?_, statusA.trans statusB.symm, ?_⟩
      · simp only [Schedule.refusal, Schedule.prefix, same.1, public_frame same]
      · change finishA.readReg64 .x0 = 0 → _
        simp [statusA]
    | succeeded enough _ _ => exact (enough (same.1 ▸ small)).elim
  | succeeded enoughA bodyA writtenA =>
    cases b with
    | refused small _ => exact (enoughA (same.1.symm ▸ small)).elim
    | succeeded _ bodyB writtenB =>
      obtain ⟨sameBody, sameTrace⟩ := bodyA.public same left right bodyB
      obtain ⟨sizeA, bytesA⟩ := writtenA.body left.1
      obtain ⟨sizeB, bytesB⟩ := writtenB.body right.1
      refine ⟨?_, writtenA.status.trans writtenB.status.symm, fun _ => ⟨?_, ?_⟩⟩
      · simp only [Schedule.success, Schedule.prefix, same.1, public_frame same, sameTrace]
      · rw [sizeA, sizeB, sameBody]
      · rw [bytesA, bytesB, sameBody]

theorem replay_observations (s : Invocation) (admitted : CallEntry s) :
    ∃ finish steps trace, completed s (withCpu s finish) steps trace ∧ InvocationObservation s finish trace := by
  obtain ⟨finish, steps, trace, path, _, result, seen⟩ := replay_frame_compress_observed s admitted.1 admitted.2
  have counted : Counted s.place.code (eligible s) s.cpu finish steps trace := path.counted
  have run := counted.complete result.ret admitted.1.link_not_eligible
    (counted.nonzero_at_continuation admitted.1 result.ret)
  exact ⟨finish, steps, trace, ⟨rfl, run⟩, seen⟩

/-- Old writable data and unobserved registers may differ. Actual retirement is
controlled by the addresses, capacities, source bytes and caller continuation. -/
theorem completed_public {s t a b : Invocation} {n m : Nat} {xs ys : List Access}
    (left : CallEntry s) (right : CallEntry t) (same : publicEq s t)
    (runA : completed s a n xs) (runB : completed t b m ys) :
    n = m ∧ xs = ys ∧ sameOutcome a b := by
  obtain ⟨f, _, _, cf, af⟩ := replay_observations s left
  obtain ⟨g, _, _, cg, bg⟩ := replay_observations t right
  obtain ⟨leftCpu, _, leftEvents⟩ := runA.2.deterministic cf.2
  obtain ⟨rightCpu, _, rightEvents⟩ := runB.2.deterministic cg.2
  obtain ⟨trace, outcome⟩ := af.public left right same bg
  have eqTrace := leftEvents.trans (trace.trans rightEvents.symm)
  have resultA : a = withCpu s f := by
    cases a
    cases runA.1
    cases leftCpu
    rfl
  have resultB : b = withCpu t g := by
    cases b
    cases runB.1
    cases rightCpu
    rfl
  refine ⟨?_, eqTrace, resultA.symm ▸ resultB.symm ▸ outcome⟩
  exact runA.2.stepsFromEvents.symm.trans ((congrArg fetchCount eqTrace).trans runB.2.stepsFromEvents)

end Snappy.FrameCompress.ARM64
