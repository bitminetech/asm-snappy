import SnappyProofs.FrameUncompress.X86_64ChunkReplay
import SnappyProofs.FrameUncompress.X86_64Enter

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)

abbrev FrameLoopSchedule (start : Invocation) (trace : List (List Access)) : Prop :=
  loopSchedule start.place.bytes start.place.length (IterationSchedule start) (endLoopEvents start.place)
    start.place.bytes.size 0 ByteArray.empty trace

def FunctionBodySchedule (start : Invocation) (trace : List (List Access)) : Prop :=
  if start.place.capacity < 24 + start.place.length then
    trace = entryEvents start ++ refusalEvents start.place.code .capacity
  else
    ∃ body, FrameLoopSchedule start body ∧ trace = (entryEvents start ++ acceptedEvents start.place) ++ body

def FunctionSchedule (start : Invocation) (trace : List (List Access)) : Prop :=
  ∃ body, FunctionBodySchedule start body ∧ trace = body ++ exitEvents start.place

def frameModel (start : Invocation) : LoopMachine Cpu (List Access) where
  path := Path start.place.code
  owns := fun earlier trace => EntryWritten start.place earlier → OwnsRows start.place earlier trace
  running s used bytes := LoopCursor start s used bytes ∧ s.flags.df = false
  success s bytes used := FinishState start s ∧ FinishState.result start s (.ok (bytes, used))
  failure s reason := FinishState start s ∧ FinishState.result start s (.error reason)

set_option maxRecDepth 27000 in
set_option maxHeartbeats 9000000 in
theorem replayFrameLoop {start : Invocation} (entry : Entry start) {s : Cpu}
    (ready : LoopCursor start s 0 ByteArray.empty) (direction : s.flags.df = false) :
    ∃ final trace, Path start.place.code trace s final ∧ FrameLoopSchedule start trace ∧
      (∀ earlier, EntryWritten start.place earlier → OwnsRows start.place earlier trace) ∧
      trace.length ≤ 40 + 780 * start.place.bytes.size + 19 * start.place.length ∧
      FinishState start final ∧
      FinishState.result start final
        (SnappyReference.readFrameChunks start.place.length true start.place.bytes.toList ByteArray.empty 0
          start.place.bytes.size) := by
  let model := frameModel start
  have join {earlier head tail} (first : model.owns earlier head) (last : model.owns (earlier ++ head) tail) :
      model.owns earlier (head ++ tail) := by
    intro known
    exact (first known).append (last (known.extend _))
  have finish {now : Cpu} {used : Nat} {out : ByteArray} (loop : model.running now used out)
      (enough : out.size = start.place.length) :
      ∃ final, model.path (endLoopEvents start.place) now final ∧
        (∀ earlier, model.owns earlier (endLoopEvents start.place)) ∧
        (endLoopEvents start.place).length ≤ 40 ∧ model.success final out used := by
    obtain ⟨final, exit, state, exactValue⟩ := endLoop entry loop.1 enough
    have cap : 24 ≤ start.place.capacity := by have := loop.1.capacity; omega
    refine ⟨final, exit, (fun previous known => endLoopScope entry previous cap known), ?_, state, exactValue⟩
    simp [endLoopEvents, publishEvents, gateTrace]
  have advance {now : Cpu} {used : Nat} {out : ByteArray} (loop : model.running now used out)
      (pending : out.size < start.place.length) :
      ∃ final trace, model.path trace now final ∧ (∀ earlier, model.owns earlier trace) ∧ IterationSchedule start used out trace ∧
        match nextChunk (start.place.length - out.size) (decide (used = 0)) (remaining start.place.bytes used) with
        | .error why => trace.length ≤ 40 + 780 * (remaining start.place.bytes used).length +
            19 * (start.place.length - out.size) ∧ model.failure final why
        | .ok next => trace.length ≤ 780 * next.consumed + 19 * next.length ∧
            (⟨next.decoded.toArray⟩ : ByteArray).size = next.length ∧
            next.tail = remaining start.place.bytes (used + next.consumed) ∧
            model.running final (used + next.consumed) (out ++ ⟨next.decoded.toArray⟩) := by
    obtain ⟨final, trace, path, schedule, ownership, exercised⟩ := replayChunk entry loop.1 loop.2 pending
    refine ⟨final, trace, path, (fun earlier _ => ownership earlier), schedule, ?_⟩
    generalize result : nextChunk (start.place.length - out.size) (decide (used = 0))
      (remaining start.place.bytes used) = selection at exercised ⊢
    cases selection with
    | error why => exact exercised
    | ok packet =>
      obtain ⟨ticks, size, remainingTail, newLoop⟩ := exercised
      exact ⟨ticks, size, remainingTail, newLoop, path.direction.trans loop.2⟩
  have maxFuel : (remaining start.place.bytes 0).length ≤ start.place.bytes.size := by
    rw [remainingSize, Nat.sub_zero]
    exact Nat.le_refl _
  obtain ⟨final, trace, path, ownership, schedule, bound, result⟩ := executeLoop model start.place.bytes start.place.length
    780 19 40 (IterationSchedule start) (endLoopEvents start.place)
    (fun a b => a.append b) join (fun h => h.1.outputBound)
    finish advance start.place.bytes.size (used := 0) (output := ByteArray.empty) ⟨ready, direction⟩ maxFuel
  rw [remainingSize, Nat.sub_zero] at bound
  have source : remaining start.place.bytes 0 = start.place.bytes.toList := rfl
  rw [source] at result
  change model.result final
    (SnappyReference.readFrameChunks start.place.length true start.place.bytes.toList ByteArray.empty 0
      start.place.bytes.size) at result
  refine ⟨final, trace, path, schedule, ownership, bound, ?_⟩
  generalize SnappyReference.readFrameChunks start.place.length true start.place.bytes.toList ByteArray.empty 0
    start.place.bytes.size = returnValue at result ⊢
  cases returnValue with
  | error why => exact result
  | ok both =>
    obtain ⟨bytes, used⟩ := both
    exact result

set_option maxRecDepth 27000 in
theorem verifiedFunction {start : Invocation} (entry : Entry start) :
    ∃ final trace, Runs start {start with cpu := final} trace.length trace ∧ FunctionSchedule start trace ∧
      OwnsRows start.place [] trace ∧
      trace.length ≤ 72 + 780 * start.place.bytes.size + 19 * start.place.length ∧
      ReferenceAt start final ∧ ABI start {start with cpu := final} ∧ Effects start {start with cpu := final} ∧
      CellFrame start final.mem := by
  have prefixBound : (entryEvents start).length ≤ 18 := by
    by_cases short : start.place.capacity < 24 <;>
      simp [entryEvents, argumentTrace, capacityTrace, saveTrace, short]
  have exitBound : (exitEvents start.place).length = 8 := rfl
  have finishCall {s : Cpu} {trace : List (List Access)} (execution : Path start.place.code trace start.cpu s)
      (schedule : FunctionBodySchedule start trace)
      (ownership : OwnsRows start.place [] trace) (written : EntryWritten start.place trace)
      (ticks : trace.length ≤ 64 + 780 * start.place.bytes.size + 19 * start.place.length)
      (ready : FinishState start s)
      (value : FinishState.result start s (SnappyReference.frameUncompress start.place.bytes start.place.length start.place.capacity)) :
      ∃ final observed, Runs start {start with cpu := final} observed.length observed ∧ FunctionSchedule start observed ∧
        OwnsRows start.place [] observed ∧
        observed.length ≤ 72 + 780 * start.place.bytes.size + 19 * start.place.length ∧
        ReferenceAt start final ∧ ABI start {start with cpu := final} ∧ Effects start {start with cpu := final} ∧
        CellFrame start final.mem := by
    obtain ⟨final, tail, exit, pc, memory, status, abi⟩ :=
      replayExit entry ready.pc ready.localStack ready.live ready.cells ready.saved execution.direction
    have all := execution.append tail
    have stable := all.environment
    have tailOwned : OwnsRows start.place ([] ++ trace) (exitEvents start.place) := by
      simpa only [List.nil_append] using exitScope entry trace written
    refine ⟨final, _, ⟨rfl, rfl, pc, exit, all⟩, ⟨trace, schedule, rfl⟩, ownership.append tailOwned, ?_, ?_, abi,
      ⟨rfl, congrArg (·.2.1) stable, congrArg (·.2.2.1) stable, congrArg (·.2.2.2.1) stable,
        congrArg (·.2.2.2.2.1) stable, congrArg (·.2.2.2.2.2) stable⟩, memory.symm ▸ ready.cells⟩
    · rw [List.length_append, exitBound]
      omega
    · unfold ReferenceAt
      rw [memory]
      refine ⟨ready.capacity, ?_⟩
      generalize SnappyReference.frameUncompress start.place.bytes start.place.length start.place.capacity = answer at value ⊢
      cases answer with
      | error why => exact status.trans value
      | ok result =>
        obtain ⟨bytes, used⟩ := result
        exact ⟨status.trans value.1, value.2⟩
  by_cases short : start.place.capacity < 24 + start.place.length
  · obtain ⟨after, path, pc, live, stack, status, memory⟩ := refuseEntry entry short
    have owned := (entryScope entry []).append (refusalScope entry ([] ++ entryEvents start) .capacity)
    refine finishCall path (by simp only [FunctionBodySchedule, short, ite_true]) owned ((entryWritten start).extend _) ?_
      ⟨pc, stack, live, memory.frame, memory.saved, memory.capacityWord⟩ ?_
    · rw [List.length_append]
      have extra : (refusalEvents start.place.code .capacity).length = 2 := rfl
      omega
    · simpa [SnappyReference.frameUncompress, SnappyReference.byteListHeaderSize, short, FinishState.result,
        SnappyReference.Refusal.status] using status
  · obtain ⟨s, entryTrace, init⟩ := enterLoop entry (Nat.le_of_not_gt short)
    obtain ⟨after, trace, loop, schedule, ownership, bound, finish, result⟩ :=
      replayFrameLoop entry init (entryTrace.direction.trans entry.direction)
    have plan : FunctionBodySchedule start ((entryEvents start ++ acceptedEvents start.place) ++ trace) := by
      simp only [FunctionBodySchedule, short, ite_false]
      exact ⟨trace, schedule, rfl⟩
    have written := (entryWritten start).extend (acceptedEvents start.place)
    have owned := (entryScope entry []).append (acceptedScope entry ([] ++ entryEvents start))
    have whole := owned.append (by simpa only [List.nil_append] using ownership _ written)
    refine finishCall (entryTrace.append loop) plan whole (written.extend _) ?_ finish ?_
    · simp only [List.length_append, acceptedEvents, List.length_cons, List.length_nil]
      omega
    · simpa [SnappyReference.frameUncompress, SnappyReference.byteListHeaderSize, short] using result

theorem functionSchedulePublic {left right : Invocation} (a : Entry left) (b : Entry right)
    (same : left.place = right.place) {first second : List (List Access)}
    (planA : FunctionSchedule left first) (planB : FunctionSchedule right second) : first = second := by
  obtain ⟨bodyA, planA, rfl⟩ := planA
  obtain ⟨bodyB, planB, rfl⟩ := planB
  unfold FunctionBodySchedule at planA planB
  have front : entryEvents left = entryEvents right := by
    simp only [entryEvents, argumentTrace, capacityTrace, same]
  have exits : exitEvents left.place = exitEvents right.place := congrArg exitEvents same
  by_cases short : right.place.capacity < 24 + right.place.length
  · have shortLeft : left.place.capacity < 24 + left.place.length := by simpa only [same] using short
    rw [ite_eq_left shortLeft] at planA
    rw [ite_eq_left short] at planB
    rw [planA, planB, front, exits, same]
  · have enoughLeft : ¬left.place.capacity < 24 + left.place.length := by simpa only [same] using short
    rw [ite_eq_right enoughLeft] at planA
    rw [ite_eq_right short] at planB
    obtain ⟨loopA, pathA, rfl⟩ := planA
    obtain ⟨loopB, pathB, rfl⟩ := planB
    change loopSchedule _ _ (IterationSchedule left) _ _ _ _ _ at pathA
    have pathB' : loopSchedule left.place.bytes left.place.length (IterationSchedule right) (endLoopEvents right.place)
        left.place.bytes.size 0 ByteArray.empty loopB := by simpa only [same] using pathB
    have loops := loopSchedulePublic (stream := left.place.bytes) (length := left.place.length)
      (leftChunk := IterationSchedule left) (rightChunk := IterationSchedule right) (congrArg endLoopEvents same)
      (fun p q => iterationPublic a b same p q)
      left.place.bytes.size 0 ByteArray.empty pathA pathB'
    rw [loops, front, exits, same]

end Snappy.FrameUncompress.X86_64
