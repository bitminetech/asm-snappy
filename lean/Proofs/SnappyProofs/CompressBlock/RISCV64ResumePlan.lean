import SnappyProofs.CompressBlock.RISCV64PublicInputs
import SnappyProofs.CompressBlock.RISCV64RefreshPrior
import SnappyProofs.CompressBlock.RISCV64RefreshActive
import SnappyProofs.CompressBlock.RISCV64RefreshRetry

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event)

set_option maxRecDepth 65536
set_option maxHeartbeats 17000000

inductive ResumeAction where
  | suffix
  | adjacent (candidate : Nat)
  | retry
  deriving DecidableEq

def priorTable (start : Call) (level ending : Nat) (memory : Memory) : Memory :=
  updateSlot start memory (priorIndex start level ending) (ending - 1)

def adjacentCandidate (start : Call) (level ending : Nat) (memory : Memory) : Nat :=
  ((priorTable start level ending memory).read16 (tableSlot start (activeIndex start level ending))).toNat

def resumeAction (start : Call) (level ending : Nat) (memory : Memory) : ResumeAction :=
  if ending < start.input.length - 15 then
    let candidate := adjacentCandidate start level ending memory
    if wordAt start ending = wordAt start candidate then .adjacent candidate else .retry
  else .suffix

def refreshedMemory (start : Call) (level ending : Nat) (memory : Memory) : Memory :=
  if ending < start.input.length - 15 then
    updateSlot start (priorTable start level ending memory) (activeIndex start level ending) ending
  else memory

def resumedTrace (start : Call) (level ending : Nat) (memory : Memory) : List Event :=
  if ending < start.input.length - 15 then
    let candidate := adjacentCandidate start level ending memory
    ((refreshGateTrace start.code ++ refreshPriorTrace start level ending) ++
      refreshActiveTrace start level ending candidate) ++
      (if wordAt start ending = wordAt start candidate then [] else retryTrace start ending)
  else refreshGateTrace start.code

theorem retryIndex_public {left right : Call} (le : Entry image left) (re : Entry image right)
    (shared : PublicEq left right) {ending level : Nat} (inside : ending + 5 ≤ left.input.length) :
    retryIndex left level ending = retryIndex right level ending := by
  unfold retryIndex
  rw [sourceWord_public le re shared (by omega : ending + 1 + 4 ≤ left.input.length)]

theorem resumePlan_public {left right : Call} (le : Entry image left) (re : Entry image right)
    (shared : PublicEq left right) {level ending : Nat} (valid : level ≤ 6)
    {before after : Memory} (table : TableValuesAgree left right before after level)
    (bounded : ValidTable left before level ending) :
    resumeAction left level ending before = resumeAction right level ending after ∧
      resumedTrace left level ending before = resumedTrace right level ending after ∧
      TableValuesAgree left right (refreshedMemory left level ending before) (refreshedMemory right level ending after) level := by
  have equivalentLen := publicLength shared
  by_cases near : ending < left.input.length - 15
  · have nearRight : ending < right.input.length - 15 := by omega
    have priorWord := sourceWord_public le re shared (position := ending - 1) (by omega)
    have activeWord := sourceWord_public le re shared (position := ending) (by omega)
    have prevHash : priorIndex left level ending = priorIndex right level ending := by
      rw [priorIndex, priorIndex, priorWord]
    have currentHash : activeIndex left level ending = activeIndex right level ending := by
      rw [activeIndex, activeIndex, activeWord]
    have priorBound : priorIndex left level ending < tableCapacity level := hashFits _ valid
    have activeBound : activeIndex left level ending < tableCapacity level := hashFits _ valid
    have previous : TableValuesAgree left right (priorTable left level ending before)
        (priorTable right level ending after) level := by
      rw [priorTable, priorTable, ← prevHash]
      exact table.update valid priorBound _
    have chosen : adjacentCandidate left level ending before = adjacentCandidate right level ending after := by
      unfold adjacentCandidate
      rw [← currentHash, previous _ activeBound]
    have previousBounds : ValidTable left (priorTable left level ending before) level ending := by
      intro i inside
      unfold priorTable updateSlot
      by_cases same : i = priorIndex left level ending
      · subst i
        rw [table_store_same, BitVec.toNat_ofNat]
        have len := le.count
        rw [Nat.mod_eq_of_lt (by omega : ending - 1 < 65536)]
        have activeEarlier := bounded (priorIndex left level ending) priorBound
        omega
      · have cap := (tableCapacity_bounds valid).2
        rw [table_store_other left before _ (by omega) (by omega) same]
        exact bounded i inside
    have candidateOrder : adjacentCandidate left level ending before < ending :=
      previousBounds _ activeBound
    have candidateWord := sourceWord_public le re shared (position := adjacentCandidate left level ending before) (by omega)
    have e0 : refreshGateTrace left.code = refreshGateTrace right.code := congrArg refreshGateTrace shared.code
    have e1 : refreshPriorTrace left level ending = refreshPriorTrace right level ending := by
      simp only [refreshPriorTrace, refreshHashTrace, priorSlotTrace, tableSlot, shared.code, shared.source,
        shared.scratch, prevHash]
    have e2 : refreshActiveTrace left level ending (adjacentCandidate left level ending before) =
        refreshActiveTrace right level ending (adjacentCandidate right level ending after) := by
      simp only [refreshActiveTrace, refreshHashTrace, refreshSlotTrace, tableSlot, currentHash,
        shared.code, shared.source, shared.scratch, chosen]
    have e3 : retryTrace left ending = retryTrace right ending := by
      simp only [retryTrace, refreshHashTrace, shared.code, shared.source]
    refine ⟨?_, ?_, ?_⟩
    · simp only [resumeAction, ite_eq_left near, ite_eq_left nearRight]
      rw [activeWord, candidateWord, chosen]
    · simp only [resumedTrace, ite_eq_left near, ite_eq_left nearRight]
      rw [e0, e1, e2, e3, activeWord, candidateWord, chosen]
    · simp only [refreshedMemory, ite_eq_left near, ite_eq_left nearRight, ← currentHash]
      exact previous.update valid activeBound _
  · have nearRight : ¬ending < right.input.length - 15 := by omega
    exact ⟨by simp [resumeAction, near, nearRight],
      by simp [resumedTrace, near, nearRight, shared.code], by simpa [refreshedMemory, near, nearRight] using table⟩

end Snappy.CompressBlock.RISCV64
