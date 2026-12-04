import SnappyProofs.CompressBlock.RISCV64PublicInputs
import SnappyProofs.CompressBlock.RISCV64ProbeBody
import SnappyProofs.CompressBlock.RISCV64ProbeAdvance

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event)

set_option maxRecDepth 65536
set_option maxHeartbeats 22000000

def scanIterationTrace (start : Call) (position next candidate index : Nat) : List Event :=
  advanceTrace start.code ++ probeBodyTrace start position next candidate index

/-- The shared source words and the slots populated by this call determine
the skipped probes and the resulting logical match, independently of
unrelated raw memory. -/
inductive ScanPlan (start : Call) (level : Nat) :
    Nat → Nat → Nat → Memory → Memory → Option (Nat × Nat) → List Event → Prop
  | stopped {position skip index memory}
      (stop : start.input.length - 15 < position + skip / 32) :
      ScanPlan start level position skip index memory memory none (advanceTrace start.code)
  | hit {position skip index candidate memory}
      (indexFit : index < tableCapacity level)
      (progress : position < position + skip / 32)
      (within : position + skip / 32 ≤ start.input.length - 15)
      (earlier : candidate < position)
      (read : candidate = (memory.read16 (tableSlot start index)).toNat)
      (same : wordAt start position = wordAt start candidate) :
      ScanPlan start level position skip index memory (updateSlot start memory index position)
        (some (position, candidate)) (scanIterationTrace start position (position + skip / 32) candidate index)
  | miss {position skip index candidate memory final result trace}
      (indexFit : index < tableCapacity level)
      (progress : position < position + skip / 32)
      (within : position + skip / 32 ≤ start.input.length - 15)
      (earlier : candidate < position)
      (read : candidate = (memory.read16 (tableSlot start index)).toNat)
      (different : wordAt start position ≠ wordAt start candidate)
      (rest : ScanPlan start level (position + skip / 32) (skip + skip / 32)
        (hashValue (wordAt start (position + skip / 32)) level).toNat
        (updateSlot start memory index position) final result trace) :
      ScanPlan start level position skip index memory final result
        (scanIterationTrace start position (position + skip / 32) candidate index ++ trace)

private theorem iterationTrace_public {left right : Call} (shared : PublicEq left right)
    (position next candidate index : Nat) :
    scanIterationTrace left position next candidate index = scanIterationTrace right position next candidate index := by
  simp only [scanIterationTrace, probeBodyTrace, probeEvents, comparisonTrace, tableSlot,
    shared.code, shared.source, shared.scratch]

theorem ScanPlan.publicAgreement {left right : Call} (leftEntry : Entry image left) (rightEntry : Entry image right)
    (shared : PublicEq left right) {level : Nat} (bound : level ≤ 6) (large : 17 ≤ left.input.length)
    {position skip index : Nat} {a b finalLeft finalRight : Memory} {nextLeft nextRight : Option (Nat × Nat)}
    {traceLeft traceRight : List Event}
    (prior : TableValuesAgree left right a b level)
    (leftPlan : ScanPlan left level position skip index a finalLeft nextLeft traceLeft)
    (rightPlan : ScanPlan right level position skip index b finalRight nextRight traceRight) :
    nextLeft = nextRight ∧ traceLeft = traceRight ∧ TableValuesAgree left right finalLeft finalRight level := by
  have lengths := publicLength shared
  induction leftPlan generalizing b finalRight nextRight traceRight with
  | stopped stop =>
    cases rightPlan with
    | stopped _ =>
      exact ⟨rfl, congrArg advanceTrace shared.code, prior⟩
    | hit _ _ within _ _ _ => omega
    | miss _ _ within _ _ _ _ => omega
  | @hit position skip index candidate a indexFit progress within earlier picked same =>
    cases rightPlan with
    | stopped stop => omega
    | hit fit' progress' within' earlier' picked' same' =>
      have readEq := congrArg BitVec.toNat (prior index indexFit)
      have matchIndex := picked.trans (readEq.trans picked'.symm)
      cases matchIndex
      exact ⟨rfl, iterationTrace_public shared _ _ _ _, prior.update bound indexFit _⟩
    | miss _ _ _ _ picked' disagree rest =>
      have readEq := congrArg BitVec.toNat (prior index indexFit)
      have fromTable := picked.trans (readEq.trans picked'.symm)
      cases fromTable
      have current := sourceWord_public leftEntry rightEntry shared (position := position) (by omega)
      have priorWord := sourceWord_public leftEntry rightEntry shared (position := candidate) (by omega)
      exact (disagree (current.symm.trans (same.trans priorWord))).elim
  | @miss position skip index candidate a final result trace indexFit progress within earlier picked different rest ih =>
    cases rightPlan with
    | stopped stop => omega
    | hit _ _ _ _ picked' same =>
      have readEq := congrArg BitVec.toNat (prior index indexFit)
      have fromTable := picked.trans (readEq.trans picked'.symm)
      cases fromTable
      have current := sourceWord_public leftEntry rightEntry shared (position := position) (by omega)
      have priorWord := sourceWord_public leftEntry rightEntry shared (position := candidate) (by omega)
      exact (different (current.trans (same.trans priorWord.symm))).elim
    | miss _ _ _ _ picked' disagree tail =>
      have readEq := congrArg BitVec.toNat (prior index indexFit)
      have fromTable := picked.trans (readEq.trans picked'.symm)
      cases fromTable
      have nextWord := sourceWord_public leftEntry rightEntry shared (position := position + skip / 32) (by omega)
      rw [← nextWord] at tail
      obtain ⟨outcome, later, table⟩ := ih (prior.update bound indexFit _) tail
      exact ⟨outcome, by rw [iterationTrace_public shared, later], table⟩

end Snappy.CompressBlock.RISCV64
