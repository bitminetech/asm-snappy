import SnappyProofs.Compress.X86_64Functional
import SnappyProofs.Compress.X86_64PublicBlock

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access)

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

theorem LoopReplay.relative {s t : Invocation} (verified : CalleeRelative)
    (leftEntry : Entry s) (rightEntry : Entry t) (placement : s.place = t.place)
    {a x : Cpu} {position : Nat} {elements last : List UInt8} {steps : Nat} {trace : List Access}
    (left : LoopReplay s a position elements x last steps trace)
    {b y : Cpu} {rightElems : List UInt8} {rightSteps : Nat} {rightTrace : List Access}
    (right : LoopReplay t b position elements y rightElems rightSteps rightTrace) :
    trace = rightTrace ∧ last = rightElems := by
  induction left generalizing b y rightElems rightSteps rightTrace with
  | done complete _ =>
    cases right with
    | done => exact ⟨rfl, rfl⟩
    | more remaining _ _ =>
      rw [← placement, complete] at remaining
      omega
  | @more before mid final index old last data n m h k remaining first _ ih =>
    cases right with
    | done complete _ =>
      rw [placement, complete] at remaining
      omega
    | @more beforeQ midQ finalQ _ _ lastQ dataQ nQ mQ hQ kQ moreQ second restQ =>
      obtain ⟨sameBytes, sameTrace⟩ := first.relative verified leftEntry rightEntry placement second
      subst dataQ
      have sameChunk : chunkSize s.place index = chunkSize t.place index := by rw [placement]
      rw [← sameChunk] at restQ
      obtain ⟨sameTail, sameLast⟩ := ih restQ
      exact ⟨by rw [sameTrace, sameTail], sameLast⟩

theorem TraceLayout.relative {s t : Invocation} (verified : CalleeRelative)
    (leftEntry : Entry s) (rightEntry : Entry t) (place : s.place = t.place)
    {a b : Cpu} {left right : List Access}
    (first : TraceLayout s a left) (second : TraceLayout t b right) :
    left = right ∧ (refused s.place = none →
      outputCount {s with cpu := a} = outputCount {t with cpu := b} ∧
      outputBytes {s with cpu := a} = outputBytes {t with cpu := b}) := by
  have route : refused s.place = refused t.place := congrArg refused place
  cases first with
  | large l =>
    cases second with
    | large r => exact ⟨by rw [place], fun h => by rw [l] at h; cases h⟩
    | short r => rw [l, r] at route; cases route
    | success r _ _ _ => rw [l, r] at route; cases route
  | short l =>
    cases second with
    | large r => rw [l, r] at route; cases route
    | short r => exact ⟨by rw [place], fun h => by rw [l] at h; cases h⟩
    | success r _ _ _ => rw [l, r] at route; cases route
  | success l firstLoop firstBytes firstCount =>
    cases second with
    | large r => rw [l, r] at route; cases route
    | short r => rw [l, r] at route; cases route
    | success r secondLoop secondBytes secondCount =>
      obtain ⟨sameTrace, elements⟩ :=
        firstLoop.relative verified leftEntry rightEntry place secondLoop
      refine ⟨by rw [place, sameTrace], fun _ => ⟨?_, ?_⟩⟩
      · rw [firstCount, secondCount, elements, place]
      · rw [firstBytes, secondBytes, elements, place]

def expectedStatus (p : Placement) : Val :=
  match refused p with
  | some refusal => BitVec.ofNat 64 refusal.status
  | none => 0#64

theorem Complete.status {s : Invocation} {finish : Cpu} {n : Nat} {data : List Access}
    (run : Complete s finish n data) : finish.regs.rax = expectedStatus s.place := by
  have response := run.reference
  unfold Reference at response
  unfold expectedStatus
  split
  · rename_i reason route
    rw [route] at response
    exact response.2.1
  · rename_i route
    rw [route] at response
    exact response.2.1

theorem Complete.relative {s t : Invocation} (verified : CalleeRelative)
    (left : Entry s) (right : Entry t) (places : s.place = t.place)
    {a b : Cpu} {n m : Nat} {first second : List Access}
    (x : Complete s a n first) (y : Complete t b m second) :
    n = m ∧ first = second ∧ SameOutcome {s with cpu := a} {t with cpu := b} := by
  obtain ⟨observed, output⟩ := x.layout.relative verified left right places y.layout
  have counts : n = m := x.path.count.symm.trans (observed.symm ▸ y.path.count)
  refine ⟨counts, observed, ?_, ?_, ?_⟩
  · change a.regs.rax = b.regs.rax
    rw [x.status, y.status, places]
  · change a.rip = b.rip
    exact x.abi.1.trans ((congrArg Placement.caller places).trans y.abi.1.symm)
  · intro successful
    apply output
    cases variant : refused s.place with
    | none => rfl
    | some reason =>
      have coded := x.status
      rw [expectedStatus, variant, successful] at coded
      cases reason <;> first | contradiction | exact (by decide : (0#64) ≠ _) coded

theorem equalWithVerifiedBlock (verified : CalleeRelative) : SnappyProofs.Equal expected where
  terminates := by
    intro start entry
    obtain ⟨final, steps, trace, run⟩ := complete entry
    exact ⟨{start with cpu := final}, steps, trace, rfl, run.abi.1, run.path⟩
  correct := by
    intro start finish steps trace entry actual
    have run := complete_unique entry actual
    have same := actual.1
    rw [same]
    exact ⟨run.bound, run.reference, run.footprint, run.abi, rfl, run.path.world⟩
  publicTrace := by
    intro left right lastLeft lastRight stepsLeft stepsRight first second leftEntry rightEntry agree runLeft runRight
    have data := (complete_unique leftEntry runLeft).relative verified leftEntry rightEntry agree
      (complete_unique rightEntry runRight)
    exact ⟨data.1, data.2.1⟩
  isolated := by
    intro left right lastLeft lastRight stepsLeft stepsRight first second leftEntry rightEntry agree runLeft runRight
    have data := (complete_unique leftEntry runLeft).relative verified leftEntry rightEntry agree
      (complete_unique rightEntry runRight)
    rwa [runLeft.1, runRight.1]

end Snappy.Compress.X86_64
