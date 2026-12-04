import SnappyProofs.FrameUncompress.RISCV64Period
import SnappyProofs.FrameUncompress.RISCV64ReferenceReturn
import SnappyProofs.FrameUncompress.RISCV64Outcome

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open Snappy.ReadLength.RISCV64 (Event)
open SnappyProofs.RISCV64Scalar
open SnappyReference

def nativeLoop (start : Invocation) : LoopMachine (Cursor start) Event where
  path trace a b := Path start.place.code trace a.machine b.machine
  owns earlier trace := Owned start.place (openingTrace start.place ++ earlier) trace
  running cursor used out := LoopReady start cursor used out
  success cursor out used := Finished start cursor 0#64 ∧ Published start cursor.memory used out
  failure cursor why := Rejected start cursor why

private theorem publicationCost (p : Placement) : (publishAndReturnTrace p 0).length ≤ 18 := by
  rw [publishAndReturnTrace, gateTrace, ite_eq_left rfl, List.append_nil]
  change 18 ≤ 18
  exact Nat.le_refl _

private theorem openingCost (p : Placement) : (openingTrace p).length ≤ 40 := by
  unfold openingTrace
  rw [List.length_append]
  have known : (frameEvents p ++ argumentEvents p ++ capacityEvents p).length ≤ 38 := by
    unfold capacityEvents
    simp only [List.length_append, List.length_cons, List.length_nil]
    split <;> simp only [List.length_cons, List.length_nil] <;> change 10 + 7 + _ ≤ 38 <;> decide
  split
  · change _ + 0 ≤ _
    omega
  · change _ + 2 ≤ _
    omega

private theorem returnCost (p : Placement) (offset : Nat) : (doneTrace p offset).length ≤ 13 := by
  unfold doneTrace statusTrace
  rw [List.length_append, List.length_cons]
  have count : (returnTrace p).length = 11 := rfl
  rw [count]
  split <;> simp only [List.length_cons, List.length_nil] <;> omega

theorem replayLoop {start : Invocation} (entry : Entry start) {initial : Cursor start}
    (ready : LoopReady start initial 0 ByteArray.empty)
    (reader : SnappyProofs.Equal Snappy.ReadLength.RISCV64.contract)
    (block : SnappyProofs.Equal blockExpected) :
    ∃ after : Cursor start, ∃ trace : List Event,
      Path start.place.code trace initial.machine after.machine ∧
      Owned start.place (openingTrace start.place) trace ∧
      loopSchedule start.place.bytes start.place.length (fun u out events => events = chunkSchedule start.place u out)
        (publishAndReturnTrace start.place 0) start.place.bytes.size 0 ByteArray.empty trace ∧
      trace.length ≤ 18 + periodCost start.place * start.place.bytes.size + 18 * start.place.length ∧
      (nativeLoop start).result after
        (readFrameChunks start.place.length true start.place.bytes.toList ByteArray.empty 0 start.place.bytes.size) := by
  let p := start.place
  let m := nativeLoop start
  let exits := publishAndReturnTrace p 0
  have append {before middle after : Cursor start} {head tail : List Event}
      (first : m.path head before middle) (remaining : m.path tail middle after) :
      m.path (head ++ tail) before after := first.append remaining
  have owned {prior head tail : List Event} (first : m.owns prior head) (rest : m.owns (prior ++ head) tail) :
      m.owns prior (head ++ tail) := by
    change Owned p (openingTrace p ++ prior) (head ++ tail)
    change Owned p (openingTrace p ++ (prior ++ head)) tail at rest
    exact first.append (by simpa only [List.append_assoc] using rest)
  have finish {s : Cursor start} {used : Nat} {out : ByteArray} (loop : m.running s used out) (full : out.size = p.length) :
      ∃ after, m.path exits s after ∧ (∀ prior, m.owns prior exits) ∧ exits.length ≤ 18 ∧ m.success after out used := by
    obtain ⟨after, path, done, result⟩ := finishSuccess entry s loop full
    have cost := loop.enough
    refine ⟨after, ?_, fun past => publishAndReturnOwned entry past (by omega), publicationCost p, done, result⟩
    change Path p.code (publishAndReturnTrace p 0) s.machine after.machine
    rw [← publishAndReturnTrace_fixed p used]
    exact path
  have pending {s : Cursor start} {used : Nat} {out : ByteArray} (loop : m.running s used out) (needs : out.size < p.length) :
      ∃ after trace, m.path trace s after ∧ (∀ earlier, m.owns earlier trace) ∧
        trace = chunkSchedule p used out ∧ periodResult start after used out trace := by
    obtain ⟨after, path, safe, result⟩ := replayPeriod entry loop needs reader block
    exact ⟨after, _, path, fun prior => safe (openingTrace p ++ prior), rfl, result⟩
  have fuel : (remaining p.bytes 0).length ≤ p.bytes.size := by simp only [remainingSize, Nat.sub_zero, Nat.le_refl]
  obtain ⟨after, trace, path, ownership, canonical, bound, result⟩ :=
    executeLoop m p.bytes p.length (periodCost p) 18 18
      (fun u out events => events = chunkSchedule p u out) exits append owned
      (fun h => h.regs.outputBound) finish pending p.bytes.size ready fuel
  refine ⟨after, trace, path, ?_, canonical, ?_, ?_⟩
  · have safe := ownership []
    change Owned p (openingTrace p ++ []) trace at safe
    simpa only [List.append_nil] using safe
  · simpa only [remainingSize, Nat.sub_zero, ByteArray.size_empty] using bound
  · simpa only [ByteArray.size_empty, Nat.sub_zero, decide_true, remaining, List.drop_zero] using result

def referenceOf (p : Placement) : Except Refusal (ByteArray × Nat) :=
  frameUncompress p.bytes p.length p.capacity

def publicTrace (p : Placement) (trace : List Event) : Prop :=
  if p.capacity < 24 + p.length then trace = openingTrace p ++ doneTrace p 450 else
  ∃ loop, loopSchedule p.bytes p.length (fun u out events => events = chunkSchedule p u out)
      (publishAndReturnTrace p 0) p.bytes.size 0 ByteArray.empty loop ∧
    trace = (openingTrace p ++ loop) ++
      (match referenceOf p with | .error why => doneTrace p (refusalOffset why) | .ok _ => [])

theorem publicTraceUnique (p : Placement) {left right : List Event}
    (a : publicTrace p left) (b : publicTrace p right) : left = right := by
  unfold publicTrace at a b
  by_cases short : p.capacity < 24 + p.length
  · rw [ite_eq_left short] at a b
    exact a.trans b.symm
  · rw [ite_eq_right short] at a b
    obtain ⟨first, sa, ea⟩ := a
    obtain ⟨second, sb, eb⟩ := b
    rw [ea, eb, uniqueLoopSchedule p _ _ _ _ sa sb]

structure Completed (start : Invocation) (final : Cursor start) (trace : List Event) : Prop where
  run : Runs start (finishedCall start final) trace.length trace
  time : trace.length ≤ 78 + periodCost start.place * start.place.bytes.size + 18 * start.place.length
  ownership : Owned start.place [] trace
  reference : ReferenceAt start (finishedCall start final)
  abi : ABI start (finishedCall start final)
  effects : Effects start (finishedCall start final)
  traceEq : publicTrace start.place trace

private theorem completeReady {start : Invocation} {final : Cursor start} {trace : List Event} {status : Addr}
    (path : Path start.place.code trace start.machine final.machine) (done : Finished start final status)
    (bound : trace.length ≤ 78 + periodCost start.place * start.place.bytes.size + 18 * start.place.length)
    (ownership : Owned start.place [] trace) (reference : ReferenceAt start (finishedCall start final))
    (canonical : publicTrace start.place trace) : Completed start final trace := by
  refine ⟨⟨rfl, rfl, done.pc, final.registers, final.ram, path⟩, bound, ownership, reference, ?_, final.system, canonical⟩
  exact ⟨(final.registers.gprs 1).trans (congrArg some (done.abi 1 (by decide))),
    fun r h => (final.registers.gprs r).trans (congrArg some (done.abi r h))⟩

set_option maxRecDepth 20000 in
theorem executeFrame {start : Invocation} (entry : Entry start)
    (reader : SnappyProofs.Equal Snappy.ReadLength.RISCV64.contract)
    (block : SnappyProofs.Equal blockExpected) :
    ∃ final trace, Completed start final trace := by
  let p := start.place
  obtain ⟨opened, begin, ready⟩ := openingReplay entry
  have opening := openingOwned entry
  have cost := openingCost start.place
  by_cases short : start.place.capacity < 24 + start.place.length
  · have failed : CapacityRefused start opened := by simpa only [OpeningState, ite_eq_left short] using ready
    have reject : Rejected start opened .bufferTooSmall :=
      ⟨⟨failed.sp, failed.saved, failed.kept⟩, failed.pc, by decide, failed.capacity⟩
    obtain ⟨after, path, done⟩ := finishRefusal entry opened reject
    have bound := returnCost start.place (refusalOffset .bufferTooSmall)
    have returned : frameResult start = .error .bufferTooSmall := ite_eq_left short
    have ref := exactReference entry done.capacity (by rw [returned]; exact done)
    have canonical : publicTrace p (openingTrace p ++ doneTrace p 450) := by
      rw [publicTrace, ite_eq_left short]
    have ownsReturn : Owned start.place (openingTrace start.place) (doneTrace start.place (refusalOffset .bufferTooSmall)) := by
      simpa only [List.append_nil] using refusalOwned entry [] .bufferTooSmall
    exact ⟨after, _, completeReady (begin.append path) done (by rw [List.length_append]; omega)
      (opening.append ownsReturn) ref canonical⟩
  · have initialized : LoopReady start opened 0 ByteArray.empty := by
      simpa only [OpeningState, ite_eq_right short] using ready
    obtain ⟨loopEnd, loop, path, owns, plan, time, result⟩ := replayLoop entry initialized reader block
    have reference : frameResult start =
        readFrameChunks p.length true p.bytes.toList ByteArray.empty 0 p.bytes.size := ite_eq_right short
    rw [← reference] at result
    have through := begin.append path
    have safe := opening.append owns
    cases final : frameResult start with
    | error why =>
      rw [final] at result
      obtain ⟨after, tail, done⟩ := finishRefusal entry loopEnd (show Rejected start loopEnd why from result)
      have ref := exactReference entry done.capacity (by rw [final]; exact done)
      have time2 := returnCost start.place (refusalOffset why)
      have known : referenceOf p = .error why := final
      have canonical : publicTrace p ((openingTrace p ++ loop) ++ doneTrace p (refusalOffset why)) := by
        rw [publicTrace, ite_eq_right short]
        exact ⟨loop, plan, by rw [known]⟩
      exact ⟨after, _, completeReady (through.append tail) done
        (by simp only [List.length_append]; omega)
        (safe.append (refusalOwned entry loop why)) ref canonical⟩
    | ok pair =>
      obtain ⟨out, used⟩ := pair
      rw [final] at result
      obtain ⟨done, exact⟩ := (show Finished start loopEnd 0#64 ∧ Published start loopEnd.memory used out from result)
      have ref := exactReference entry done.capacity (by rw [final]; exact ⟨done, exact⟩)
      have known : referenceOf p = .ok (out, used) := final
      have canonical : publicTrace p (openingTrace p ++ loop) := by
        rw [publicTrace, ite_eq_right short]
        exact ⟨loop, plan, by rw [known, List.append_nil]⟩
      exact ⟨loopEnd, _, completeReady through done (by rw [List.length_append]; omega) safe ref canonical⟩

end Snappy.FrameUncompress.RISCV64
