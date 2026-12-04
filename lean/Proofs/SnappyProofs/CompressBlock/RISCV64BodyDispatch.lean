import SnappyProofs.CompressBlock.RISCV64MatchLiteral

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.UncompressBlock.RISCV64 (Covers OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

inductive BodyMode where
  | suffix
  | matched (position candidate : Nat)
  | scan (position skip index : Nat)

def resumeMode (start : Call) (level ending : Nat) (memory : Memory) : BodyMode :=
  match resumeAction start level ending memory with
  | .suffix => .suffix
  | .adjacent candidate => .matched ending candidate
  | .retry => .scan (ending + 1) 32 (retryIndex start level ending)

theorem resumeMode_public {left right : Call} (le : Entry image left) (re : Entry image right)
    (shared : PublicEq left right) {level ending : Nat} {a b : Memory}
    (same : resumeAction left level ending a = resumeAction right level ending b) :
    resumeMode left level ending a = resumeMode right level ending b := by
  unfold resumeMode
  rw [← same]
  cases chosen : resumeAction left level ending a
  · rfl
  · rfl
  · have near : ending < left.input.length - 15 := by
      by_cases inside : ending < left.input.length - 15
      · exact inside
      · rw [resumeAction, ite_eq_right inside] at chosen
        cases chosen
    change BodyMode.scan (ending + 1) 32 (retryIndex left level ending) =
      BodyMode.scan (ending + 1) 32 (retryIndex right level ending)
    rw [retryIndex_public le re shared (by omega : ending + 5 ≤ left.input.length)]

inductive BodyAt (start : Call) (c : Cursor start) (level pending : Nat) : BodyMode → Prop where
  | suffix : c.cpu.pc = start.code + 812#64 → BodyAt start c level pending .suffix
  | matched : ∀ position candidate, MatchReady start c level pending position candidate →
      BodyAt start c level pending (.matched position candidate)
  | scan : ∀ position skip index, pending < position →
      SearchReady start c level position skip index → BodyAt start c level pending (.scan position skip index)

theorem Resumed.bodyAt {start : Call} {before c : Cursor start} {level ending : Nat} {past trace : List Event}
    (next : Resumed start before c level ending past trace) :
    BodyAt start c level ending (resumeMode start level ending before.memory) := by
  have action := next.action
  unfold resumeMode
  cases chosen : resumeAction start level ending before.memory with
  | suffix =>
    rw [chosen] at action
    exact .suffix action
  | adjacent candidate =>
    rw [chosen] at action
    refine .matched ending candidate ⟨Nat.le_refl _, ?_, action.previous, action.inside,
      action.sameWord, action.index, action.candidateRegister, action.table⟩
    simpa only [Nat.lt_irrefl, ite_false] using action.pc
  | retry =>
    rw [chosen] at action
    exact .scan _ _ _ (by omega) action

inductive DispatchPlan (start : Call) (level : Nat) :
    BodyMode → Memory → Memory → Option (Nat × Nat) → List Event → Prop
  | suffix {m} : DispatchPlan start level .suffix m m none []
  | matched {m position candidate} :
      DispatchPlan start level (.matched position candidate) m m (some (position, candidate)) []
  | scan {position skip index a b outcome trace}
      (checked : ScanPlan start level position skip index a b outcome trace) :
      DispatchPlan start level (.scan position skip index) a b outcome trace

theorem DispatchPlan.publicAgreement {left right : Call} (le : Entry image left) (re : Entry image right)
    (shared : PublicEq left right) {level : Nat} (valid : level ≤ 6) (large : 17 ≤ left.input.length)
    {mode : BodyMode} {a b afterL afterR : Memory} {outcomeL outcomeR : Option (Nat × Nat)} {traceL traceR : List Event}
    (table : TableValuesAgree left right a b level)
    (first : DispatchPlan left level mode a afterL outcomeL traceL)
    (second : DispatchPlan right level mode b afterR outcomeR traceR) :
    outcomeL = outcomeR ∧ traceL = traceR ∧ TableValuesAgree left right afterL afterR level := by
  cases first with
  | suffix => cases second; exact ⟨rfl, rfl, table⟩
  | matched => cases second; exact ⟨rfl, rfl, table⟩
  | scan scanned =>
    cases second with
    | scan other => exact scanned.publicAgreement le re shared valid large table other

structure BodyDispatched (start : Call) (before after : Cursor start) (level pending : Nat)
    (emitted : ByteArray) (mode : BodyMode) (past trace : List Event) : Prop where
  ran : Path image start.code trace before.machine after.machine
  cost : trace.length ≤ 5 + 45 * (start.input.length - pending)
  keeps : ∀ r, SearchKeeps r → after.cpu.reg r = before.cpu.reg r
  outside : ∀ a, ¬start.scratchRegion.contains a 1 → after.memory.cells a = before.memory.cells a
  owns : OwnsEvents (fun a => Borrowed start a 1) past trace
  context : BodyContext start after level pending emitted
  planned : ∃ outcome, DispatchPlan start level mode before.memory after.memory outcome trace ∧
    match outcome with
    | none => after.cpu.pc = start.code + 812#64
    | some (position, candidate) => MatchReady start after level pending position candidate

/-- The only states that need a search replay are those entering the
skip loop. Adjacent matches and the suffix are already dispatched. -/
theorem dispatchBody {start : Call} (entry : Entry image start) (a : Cursor start)
    {level pending : Nat} {emitted : ByteArray} {mode : BodyMode} (bound : level ≤ 6) (large : 17 ≤ start.input.length)
    (context : BodyContext start a level pending emitted) (pc : BodyAt start a level pending mode)
    (past : List Event) (covered : ∀ i < 2 * tableCapacity level, Covers past (start.scratch + BitVec.ofNat 64 i)) :
    ∃ after : Cursor start, ∃ trace, BodyDispatched start a after level pending emitted mode past trace := by
  cases pc with
  | suffix pc =>
    exact ⟨a, [], ⟨.done _, by simp, fun _ _ => rfl, fun _ _ => rfl, by trivial, context, ⟨none, .suffix, pc⟩⟩⟩
  | matched position candidate ready =>
    exact ⟨a, [], ⟨.done _, by simp, fun _ _ => rfl, fun _ _ => rfl, by trivial, context,
      ⟨some (position, candidate), .matched, ready⟩⟩⟩
  | scan position skip index pendingBefore ready =>
    obtain ⟨after, trace, scanned⟩ := searchToHitOrEnd entry bound large position skip index a ready past covered
    have fixed : SearchFixed start after level :=
      ⟨(scanned.preserved 9 (by unfold SearchKeeps; decide)).trans context.fixed.source,
       (scanned.preserved 19 (by unfold SearchKeeps; decide)).trans context.fixed.table,
       (scanned.preserved 22 (by unfold SearchKeeps; decide)).trans context.fixed.shift,
       (scanned.preserved 23 (by unfold SearchKeeps; decide)).trans context.fixed.guard,
       (scanned.preserved 27 (by unfold SearchKeeps; decide)).trans context.fixed.multiplier⟩
    have maintained : BodyContext start after level pending emitted :=
      ⟨fixed, (scanned.preserved 18 (by unfold SearchKeeps; decide)).trans context.sourceLength,
       (scanned.preserved 24 (by unfold SearchKeeps; decide)).trans context.pendingReg,
       (scanned.preserved 21 (by unfold SearchKeeps; decide)).trans context.output,
       context.cert, context.readback.keepScratch entry (outputRoom context.cert) scanned.memoryOutside⟩
    refine ⟨after, trace, ⟨scanned.ran, ?_, scanned.preserved, scanned.memoryOutside, scanned.owns,
      maintained, ?_⟩⟩
    · have cost := scanned.count
      omega
    · obtain ⟨outcome, plan, checked⟩ := scanned.planned
      refine ⟨outcome, .scan plan, ?_⟩
      cases outcome with
      | none => exact checked
      | some found =>
        have necessary : pending < found.1 := Nat.lt_of_lt_of_le pendingBefore checked.atLeast
        refine ⟨Nat.le_of_lt necessary, ?_, checked.candidateEarlier, checked.within, checked.equalWord,
          checked.positionReg, checked.candidateReg, checked.table⟩
        simpa only [ite_eq_left necessary] using checked.pc

end Snappy.CompressBlock.RISCV64
