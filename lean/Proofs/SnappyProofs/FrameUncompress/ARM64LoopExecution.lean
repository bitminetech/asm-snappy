import SnappyProofs.FrameUncompress.ARM64LoopHeader
import SnappyProofs.FrameUncompress.EthLibChunk
import EthLib.Base.Proofs.ByteList

namespace Snappy.FrameUncompress.ARM64

open Arm64
open SnappyReference
open Snappy.UncompressBlock.ARM64 (Access ByteView)

set_option maxRecDepth 24000
set_option maxHeartbeats 7000000

def remainingBytes (origin : Invocation) (consumed : Nat) : List UInt8 := origin.bytes.toList.drop consumed

theorem remainingBytesSize (origin : Invocation) (used : Nat) :
    (remainingBytes origin used).length = origin.bytes.size - used := by
  rw [remainingBytes, List.length_drop, EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]

def periodCost (origin : Invocation) : Nat := 6 * origin.length + 700

def LoopNeed (origin : Invocation) (output : ByteArray) : Nat := origin.length - output.size

def LoopSourceSize (origin : Invocation) (used : Nat) : Nat := (remainingBytes origin used).length

structure LoopSuccess (origin : Invocation) (s : State) (output : ByteArray) (used : Nat) : Prop where
  frame : FrameReady origin s
  memory : MemoryFrame origin s.mem
  publishPC : s.pc = origin.code + 468#64
  consumes : (s.readReg64 .x24).toNat = used
  requested : (s.readReg64 .x21).toNat = origin.length
  outputAddress : s.readReg64 .x22 = origin.output
  report : s.readReg64 .x23 = origin.consumed
  finished : output.size = origin.length
  outputBytes : ByteView s.mem (origin.output + 24#64) output
  capacity : s.mem.read64 origin.output = origin.cpu.mem.read64 origin.output

structure LoopFailure (origin : Invocation) (s : State) (reason : Refusal) : Prop where
  frame : FrameReady origin s
  memory : MemoryFrame origin s.mem
  refusal : s.pc = refusalAddress origin.code reason
  valid : reason ≠ .tooLarge
  capacity : s.mem.read64 origin.output = origin.cpu.mem.read64 origin.output

def LoopExit (origin : Invocation) (s : State) : Except Refusal (ByteArray × Nat) → Prop
  | .ok (data, used) => LoopSuccess origin s data used
  | .error reason => LoopFailure origin s reason

abbrev ChunkObserver := Nat → ByteArray → List Access → Prop

def LoopSchedule (origin : Invocation) (chunk : ChunkObserver) : Nat → Nat → ByteArray → List Access → Prop
  | fuel, used, output, trace =>
    if output.size = origin.length then trace = sequentialFetch origin.code [22, 23] else
      match fuel with
      | 0 => chunk used output trace
      | fuel + 1 =>
        match nextChunk (LoopNeed origin output) (decide (used = 0)) (remainingBytes origin used) with
        | .error _ => chunk used output trace
        | .ok decoded => ∃ first rest,
          chunk used output first ∧
          LoopSchedule origin chunk fuel (used + decoded.consumed) (output ++ ⟨decoded.decoded.toArray⟩) rest ∧
          trace = first ++ rest

def ChunkStep (origin : Invocation) (schedule : ChunkObserver) : Prop :=
  ∀ (s : State) (used : Nat) (output : ByteArray), LoopReady origin s used output →
    output.size < origin.length →
    ∃ final count trace, ActualPath origin count trace s final ∧ (∀ earlier, Owned origin earlier trace) ∧
      schedule used output trace ∧
      match nextChunk (LoopNeed origin output) (decide (used = 0)) (remainingBytes origin used) with
      | .error reason =>
        count ≤ 10 + periodCost origin * LoopSourceSize origin used + 14 * LoopNeed origin output ∧
          LoopFailure origin final reason
      | .ok chunk =>
        count ≤ periodCost origin * chunk.consumed + 14 * chunk.length ∧
          (⟨chunk.decoded.toArray⟩ : ByteArray).size = chunk.length ∧
          chunk.tail = remainingBytes origin (used + chunk.consumed) ∧
          LoopReady origin final (used + chunk.consumed) (output ++ ⟨chunk.decoded.toArray⟩)

private theorem finishedLoop {origin : Invocation} {s : State} {used : Nat} {output : ByteArray}
    (entry : Entry origin) (ready : LoopReady origin s used output) (full : output.size = origin.length) :
    ∃ trace, ActualPath origin 2 trace s (demandTest origin.code s) ∧ (∀ earlier, Owned origin earlier trace) ∧
      trace = sequentialFetch origin.code [22, 23] ∧
      LoopSuccess origin (demandTest origin.code s) output used := by
  obtain ⟨rows, path, count, branch, sites⟩ := demandBranch ready
  simp only [full, ite_true] at branch
  have frame : FrameReady origin (demandTest origin.code s) :=
    ⟨ready.frame.image, ready.frame.running, ready.frame.saved, ready.frame.frame, ready.frame.aligned,
      ready.frame.readable, ready.frame.vectors⟩
  obtain ⟨replay, owned⟩ := stepsOnly entry path sites (by decide +kernel)
  exact ⟨_, count ▸ replay, owned, rfl,
    ⟨frame, ready.memory, branch, ready.index, ready.wanted, ready.output, ready.report, full,
      ready.view, ready.capacity⟩⟩

private theorem loopDone (first : Bool) (bytes : List UInt8) (output : ByteArray) (used fuel : Nat) :
    readFrameChunks 0 first bytes output used fuel = .ok (output, used) := by
  cases fuel <;> rfl

/-- Each continuing chunk consumes at least its header. The time allowance
adds the bytes read and produced by each iteration, including pre-return failures. -/
theorem executeLoop {origin : Invocation} {schedule : ChunkObserver} (entry : Entry origin) (chunk : ChunkStep origin schedule)
    (fuel : Nat) {s : State} {used : Nat} {output : ByteArray}
    (ready : LoopReady origin s used output) (fuelEnough : LoopSourceSize origin used ≤ fuel) :
    ∃ final count trace, ActualPath origin count trace s final ∧ (∀ earlier, Owned origin earlier trace) ∧
      LoopSchedule origin schedule fuel used output trace ∧
      count ≤ 10 + periodCost origin * LoopSourceSize origin used + 14 * LoopNeed origin output ∧
      LoopExit origin final (readFrameChunks (LoopNeed origin output) (decide (used = 0))
        (remainingBytes origin used) output used fuel) := by
  induction fuel generalizing s used output with
  | zero =>
    by_cases filled : output.size = origin.length
    · obtain ⟨trace, path, owned, scheduled, post⟩ := finishedLoop entry ready filled
      have need : LoopNeed origin output = 0 := by simp [LoopNeed, filled]
      rw [need, loopDone]
      exact ⟨_, 2, trace, path, owned, by simpa only [LoopSchedule, ite_eq_left filled] using scheduled, by omega, post⟩
    · have remaining : remainingBytes origin used = [] := by
        apply List.eq_nil_of_length_eq_zero
        change (remainingBytes origin used).length ≤ 0 at fuelEnough
        omega
      have less : output.size < origin.length := by have := ready.outputRange; omega
      have need : LoopNeed origin output ≠ 0 := by unfold LoopNeed; omega
      obtain ⟨final, count, trace, path, owned, scheduled, bounded⟩ := chunk s used output ready less
      rw [remaining] at bounded
      have post : LoopExit origin final (.error .truncated) := bounded.2
      refine ⟨final, count, trace, path, owned, by simpa only [LoopSchedule, ite_eq_right filled] using scheduled, bounded.1, ?_⟩
      simpa only [readFrameChunks, beq_eq_false_iff_ne.mpr need, Bool.false_eq_true, ite_false] using post
  | succ fuel ih =>
    by_cases filled : output.size = origin.length
    · obtain ⟨trace, path, owned, scheduled, post⟩ := finishedLoop entry ready filled
      have need : LoopNeed origin output = 0 := by simp [LoopNeed, filled]
      rw [need, loopDone]
      exact ⟨_, 2, trace, path, owned, by simpa only [LoopSchedule, ite_eq_left filled] using scheduled, by omega, post⟩
    · have less : output.size < origin.length := by have := ready.outputRange; omega
      have need : LoopNeed origin output ≠ 0 := by unfold LoopNeed; omega
      obtain ⟨mid, steps, trace, path, owns, scheduled, post⟩ := chunk s used output ready less
      cases decision : nextChunk (LoopNeed origin output) (decide (used = 0)) (remainingBytes origin used) with
      | error reason =>
        rw [decision] at post
        refine ⟨mid, steps, trace, path, owns, by simpa only [LoopSchedule, ite_eq_right filled, decision] using scheduled, post.1, ?_⟩
        rw [chunksStep, ite_eq_right need, decision]
        exact post.2
      | ok decoded =>
        rw [decision] at post
        obtain ⟨spent, size, tail, more⟩ := post
        obtain ⟨positive, length, quota⟩ := chunkShrinks decision
        have nextFuel : LoopSourceSize origin (used + decoded.consumed) ≤ fuel := by
          change (remainingBytes origin (used + decoded.consumed)).length ≤ fuel
          rw [← tail]
          change (remainingBytes origin used).length ≤ fuel + 1 at fuelEnough
          omega
        obtain ⟨final, moreSteps, moreTrace, continued, tailOwned, tailSchedule, bound, outcome⟩ := ih more nextFuel
        refine ⟨final, steps + moreSteps, trace ++ moreTrace, path.append continued,
          (fun earlier => (owns earlier).join (tailOwned _)), ?_, ?_, ?_⟩
        · simp only [LoopSchedule, ite_eq_right filled, decision]
          exact ⟨trace, moreTrace, scheduled, tailSchedule, rfl⟩
        · have bytesPart : LoopSourceSize origin used =
              decoded.consumed + LoopSourceSize origin (used + decoded.consumed) := by
            unfold LoopSourceSize
            rw [← tail]
            rw [← length, Nat.add_comm]
          have outputPart : LoopNeed origin output = decoded.length +
              LoopNeed origin (output ++ ⟨decoded.decoded.toArray⟩) := by
            unfold LoopNeed at quota ⊢
            rw [ByteArray.size_append, size]
            omega
          rw [bytesPart, outputPart, Nat.mul_add, Nat.mul_add]
          omega
        · rw [chunksStep, ite_eq_right need, decision]
          have notFirst : used + decoded.consumed ≠ 0 := by omega
          simp only [Except.bind]
          rw [tail]
          have wanted : LoopNeed origin (output ++ ⟨decoded.decoded.toArray⟩) =
              LoopNeed origin output - decoded.length := by
            unfold LoopNeed
            rw [ByteArray.size_append, size]
            omega
          rw [wanted] at outcome
          simpa only [notFirst, decide_false] using outcome

theorem loopSchedulePublic {left right : Invocation} {leftChunk rightChunk : ChunkObserver}
    (same : PublicEq left right)
    (compare : ∀ used out first second, leftChunk used out first → rightChunk used out second → first = second)
    (fuel used : Nat) (out : ByteArray) {first second : List Access}
    (a : LoopSchedule left leftChunk fuel used out first) (b : LoopSchedule right rightChunk fuel used out second) :
    first = second := by
  induction fuel generalizing used out first second with
  | zero =>
    by_cases full : out.size = left.length
    · have filled := full.trans same.length
      simp only [LoopSchedule, ite_eq_left full, ite_eq_left filled] at a b
      rw [a, b, same.code]
    · have notFull : ¬out.size = right.length := fun h => full (h.trans same.length.symm)
      simp only [LoopSchedule, ite_eq_right full, ite_eq_right notFull] at a b
      exact compare _ _ _ _ a b
  | succ fuel ih =>
    by_cases full : out.size = left.length
    · have filled := full.trans same.length
      simp only [LoopSchedule, ite_eq_left full, ite_eq_left filled] at a b
      rw [a, b, same.code]
    · have notFull : ¬out.size = right.length := fun h => full (h.trans same.length.symm)
      simp only [LoopSchedule, ite_eq_right full, ite_eq_right notFull] at a b
      have logical : nextChunk (LoopNeed left out) (decide (used = 0)) (remainingBytes left used) =
          nextChunk (LoopNeed right out) (decide (used = 0)) (remainingBytes right used) := by
        simp only [LoopNeed, remainingBytes, same.length, same.stream]
      rw [logical] at a
      cases resolution : nextChunk (LoopNeed right out) (decide (used = 0)) (remainingBytes right used) with
      | error why =>
        rw [resolution] at a b
        exact compare _ _ _ _ a b
      | ok decoded =>
        rw [resolution] at a b
        obtain ⟨headA, tailA, chunkA, nextA, rfl⟩ := a
        obtain ⟨headB, tailB, chunkB, nextB, rfl⟩ := b
        have tail := ih (used + decoded.consumed) (out ++ ⟨decoded.decoded.toArray⟩) nextA nextB
        rw [compare _ _ _ _ chunkA chunkB, tail]

end Snappy.FrameUncompress.ARM64
