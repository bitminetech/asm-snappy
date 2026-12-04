import SnappyProofs.UncompressBlock.ARM64Isolation
import SnappyProofs.Uncompress.ARM64Reference

namespace Snappy.UncompressBlock.ARM64

open Arm64

set_option maxRecDepth 24000
set_option maxHeartbeats 7000000

private theorem untouchedByTrace {base : Address} {before after : State} {count : Nat}
    {trace : List Access} (exec : TracedSteps base count trace before after)
    {a : Address} (unwritten : ¬StoresAt trace a) : after.mem.cells a = before.mem.cells a := by
  induction exec with
  | done _ => rfl
  | @step start finish op n events site running fetched tail ih =>
    have mem := step_memory base start op site.permitted
    have inHead : ¬StoresAt (instructionAccess start op) a := by
      rintro ⟨access, member, lane⟩
      exact unwritten ⟨access, List.mem_append_left _ member, lane⟩
    have inTail : ¬StoresAt events a := by
      rintro ⟨access, member, lane⟩
      exact unwritten ⟨access, List.mem_append_right _ member, lane⟩
    exact (ih inTail).trans (mem.outside a inHead)

theorem completed_stores_output {initial final : State} {steps : Nat} {trace : List Access}
    (entry : CallEntry initial) (execution : CompletedRun initial final steps trace)
    (successful : final.readReg64 .x0 = 0#64) :
    ∀ a, OutputByte initial a → StoresAt trace a := by
  obtain ⟨shadow, shadowSteps, shadowTrace, shadowRun, _, result, _⟩ :=
    complete_execution (restricted_entry entry)
  have checked := shadowRun.1.checked result.2.1
  obtain ⟨lifted, liftedRun, relation⟩ := checked.lift (restricted_refines entry) result.2.1
  have returned : lifted.pc = initial.readReg64 .lr := by
    have pc := congrArg State.pc relation.core
    exact pc.symm.trans shadowRun.2
  have leftOut : ¬CodeByte initial final.pc := by rw [execution.2]; exact entry.linkOutside
  have rightOut : ¬CodeByte initial lifted.pc := by rw [returned]; exact entry.linkOutside
  obtain ⟨fin, _, sameTrace⟩ := execution.1.completedUnique liftedRun leftOut rightOut
  have shadowStatus : shadow.readReg64 .x0 = 0#64 := by
    have same := congrArg (fun s : State => s.readReg64 .x0) relation.core
    exact same.trans (fin.symm ▸ successful)
  have coordinates := restricted_coordinates initial
  have good := result.2.2.2.2
  cases decoded : reference (restrictedState initial) with
  | error why =>
    rw [decoded] at good
    have bad : (0#64) = 2#64 := shadowStatus.symm.trans good
    contradiction
  | ok bytes =>
    rw [decoded] at good
    have length : bytes.size = outputSize (restrictedState initial) := by
      unfold reference at decoded
      exact Snappy.Uncompress.block_result_length decoded
    intro a owns
    obtain ⟨i, within, rfl⟩ := owns
    rw [sameTrace]
    classical
    by_cases stored : StoresAt shadowTrace (outputBase initial + BitVec.ofNat 64 i)
    · exact stored
    · exfalso
      have stable := untouchedByTrace shadowRun.1 stored
      have readable := (Bool.and_eq_true_iff.mp good.2.2.1).2
      rw [coordinates.2.2.1, length, coordinates.2.2.2] at readable
      have initialized := (stable_bytes _ _ _).mp readable i within
      have memoryUninitialized := (restricted_uninitialized initial _).mpr
        (show OutputByte initial (outputBase initial + BitVec.ofNat 64 i) from ⟨i, within, rfl⟩)
      change (restrictedState initial).mem.isLazyFree (outputBase initial + BitVec.ofNat 64 i) = true
        at memoryUninitialized
      unfold Memory.isLazyFree at initialized memoryUninitialized
      rw [stable, memoryUninitialized] at initialized
      contradiction

end Snappy.UncompressBlock.ARM64
