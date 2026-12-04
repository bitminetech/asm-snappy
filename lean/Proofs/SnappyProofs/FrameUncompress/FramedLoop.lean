import SnappyProofs.FrameUncompress.EthLibChunk
import EthLib.Base.Proofs.ByteList

namespace Snappy.FrameUncompress

open SnappyReference

def remaining (stream : ByteArray) (used : Nat) : List UInt8 := stream.toList.drop used

theorem remainingSize (stream : ByteArray) (used : Nat) :
    (remaining stream used).length = stream.size - used := by
  rw [remaining, List.length_drop, EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]

abbrev ChunkSchedule (Event : Type) := Nat → ByteArray → List Event → Prop

def loopSchedule {Event : Type} (stream : ByteArray) (length : Nat) (chunk : ChunkSchedule Event)
    (exits : List Event) : Nat → Nat → ByteArray → List Event → Prop
  | fuel, used, output, trace =>
    if output.size = length then trace = exits else
      match fuel with
      | 0 => chunk used output trace
      | fuel + 1 =>
        match nextChunk (length - output.size) (decide (used = 0)) (remaining stream used) with
        | .error _ => chunk used output trace
        | .ok next => ∃ head tail, chunk used output head ∧
            loopSchedule stream length chunk exits fuel (used + next.consumed) (output ++ ⟨next.decoded.toArray⟩) tail ∧
            trace = head ++ tail

structure LoopMachine (State Event : Type) where
  path : List Event → State → State → Prop
  owns : List Event → List Event → Prop
  running : State → Nat → ByteArray → Prop
  success : State → ByteArray → Nat → Prop
  failure : State → Refusal → Prop

def LoopMachine.result {State Event : Type} (m : LoopMachine State Event) (final : State) :
    Except Refusal (ByteArray × Nat) → Prop
  | .ok (output, used) => m.success final output used
  | .error why => m.failure final why

theorem executeLoop {State Event : Type} (m : LoopMachine State Event) (stream : ByteArray) (needed limit outputCost extra : Nat)
    (chunk : ChunkSchedule Event) (exits : List Event)
    (append : ∀ {before middle after head tail}, m.path head before middle → m.path tail middle after → m.path (head ++ tail) before after)
    (join : ∀ {earlier head tail}, m.owns earlier head → m.owns (earlier ++ head) tail → m.owns earlier (head ++ tail))
    (target : ∀ {s used output}, m.running s used output → output.size ≤ needed)
    (finish : ∀ {s used output}, m.running s used output → output.size = needed →
      ∃ after, m.path exits s after ∧ (∀ earlier, m.owns earlier exits) ∧ exits.length ≤ extra ∧ m.success after output used)
    (advance : ∀ {s used output}, m.running s used output → output.size < needed →
      ∃ after trace, m.path trace s after ∧ (∀ earlier, m.owns earlier trace) ∧ chunk used output trace ∧
        match nextChunk (needed - output.size) (decide (used = 0)) (remaining stream used) with
        | .error why => trace.length ≤ extra + limit * (remaining stream used).length + outputCost * (needed - output.size) ∧
            m.failure after why
        | .ok next => trace.length ≤ limit * next.consumed + outputCost * next.length ∧
            (⟨next.decoded.toArray⟩ : ByteArray).size = next.length ∧ next.tail = remaining stream (used + next.consumed) ∧
            m.running after (used + next.consumed) (output ++ ⟨next.decoded.toArray⟩))
    (fuel : Nat) {before : State} {used : Nat} {output : ByteArray} (ready : m.running before used output)
    (enoughFuel : (remaining stream used).length ≤ fuel) :
    ∃ final trace, m.path trace before final ∧ (∀ earlier, m.owns earlier trace) ∧
      loopSchedule stream needed chunk exits fuel used output trace ∧
      trace.length ≤ extra + limit * (remaining stream used).length + outputCost * (needed - output.size) ∧
      m.result final (readFrameChunks (needed - output.size) (decide (used = 0)) (remaining stream used) output used fuel) := by
  induction fuel generalizing before used output with
  | zero =>
    by_cases full : output.size = needed
    · obtain ⟨after, path, owned, bound, result⟩ := finish ready full
      exact ⟨after, exits, path, owned, by simp only [loopSchedule, ite_eq_left full], by omega,
        by simpa [readFrameChunks, full, LoopMachine.result] using result⟩
    · have few : remaining stream used = [] := by
        apply List.eq_nil_of_length_eq_zero
        omega
      have pending : output.size < needed := Nat.lt_of_le_of_ne (target ready) full
      have need : needed - output.size ≠ 0 := by omega
      obtain ⟨after, trace, path, owned, observed, result⟩ := advance ready pending
      rw [few] at result
      have proof : m.failure after .truncated := result.2
      exact ⟨after, trace, path, owned, by simpa only [loopSchedule, ite_eq_right full] using observed, by rw [few]; exact result.1,
        by simpa only [readFrameChunks, beq_eq_false_iff_ne.mpr need, Bool.false_eq_true, ite_false, LoopMachine.result] using proof⟩
  | succ fuel ih =>
    by_cases full : output.size = needed
    · obtain ⟨after, path, owned, bound, result⟩ := finish ready full
      exact ⟨after, exits, path, owned, by simp only [loopSchedule, ite_eq_left full], by omega,
        by simpa [readFrameChunks, full, LoopMachine.result] using result⟩
    · have pending : output.size < needed := Nat.lt_of_le_of_ne (target ready) full
      have need : needed - output.size ≠ 0 := by omega
      obtain ⟨after, trace, path, owned, observed, result⟩ := advance ready pending
      cases outcome : nextChunk (needed - output.size) (decide (used = 0)) (remaining stream used) with
      | error why =>
        rw [outcome] at result
        refine ⟨after, trace, path, owned, by simpa only [loopSchedule, ite_eq_right full, outcome] using observed, result.1, ?_⟩
        rw [chunksStep, ite_eq_right need, outcome]
        exact result.2
      | ok packet =>
        rw [outcome] at result
        obtain ⟨spent, size, tail, more⟩ := result
        obtain ⟨positive, sourceSize, quota⟩ := chunkShrinks outcome
        have nextFuel : (remaining stream (used + packet.consumed)).length ≤ fuel := by
          rw [← tail]
          omega
        obtain ⟨final, rest, continued, tailOwned, schedule, bound, outcomeAfter⟩ := ih more nextFuel
        refine ⟨final, trace ++ rest, append path continued, (fun earlier => join (owned earlier) (tailOwned _)), ?_, ?_, ?_⟩
        · simp only [loopSchedule, ite_eq_right full, outcome]
          exact ⟨trace, rest, observed, schedule, rfl⟩
        · have sourcePart : (remaining stream used).length = packet.consumed + (remaining stream (used + packet.consumed)).length := by
            rw [← tail, ← sourceSize, Nat.add_comm]
          have outputPart : needed - output.size = packet.length + (needed - (output ++ ⟨packet.decoded.toArray⟩).size) := by
            rw [ByteArray.size_append, size]
            omega
          rw [List.length_append, sourcePart, outputPart, Nat.mul_add, Nat.mul_add]
          omega
        · rw [chunksStep, ite_eq_right need, outcome]
          have notFirst : used + packet.consumed ≠ 0 := by omega
          simp only [Except.bind]
          rw [tail]
          have nextNeed : needed - (output ++ ⟨packet.decoded.toArray⟩).size = needed - output.size - packet.length := by
            rw [ByteArray.size_append, size]
            omega
          rw [nextNeed] at outcomeAfter
          simpa only [notFirst, decide_false] using outcomeAfter

end Snappy.FrameUncompress
