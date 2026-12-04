import SnappyProofs.UncompressBlock.RISCV64Public
import SnappyProofs.UncompressBlock.RISCV64Execution
import SnappyProofs.UncompressBlock.RISCV64OwnershipBody

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event containsOffset)
open EthLib.Networking.Snappy

private theorem accepted_size {call : Invocation} (entry : Entry call) {bytes : ByteArray}
    (result : (modeledReference call).toOption = some bytes) : bytes.size = call.place.output.size := by
  rw [reference_option entry] at result
  unfold suffixResult finishDecode at result
  cases h : (decompressElements call.place.output.size (call.place.input.drop 0)
      ByteArray.empty call.place.source.size).toOption with
  | none => rw [h] at result; contradiction
  | some value =>
    rw [h, Option.filter_some] at result
    split at result
    · next equality =>
      injection result with same
      subst bytes
      exact of_decide_eq_true equality
    · contradiction

private theorem mapped_of_write (memory : Memory) (address : Addr) (writable : memory.canWrite address 1 = true) :
    (memory.perm address).isSome = true := by
  cases permission : memory.perm address with
  | some p => rfl
  | none =>
    simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm, permission] at writable

private theorem Done.rawOutput {call : Invocation} {view : View} {bytes : ByteArray}
    (entry : Entry call) (done : Done call view (modeledReference call).toOption)
    (accepted : (modeledReference call).toOption = some bytes) :
    RawOutput view call.place.output.base bytes := by
  have size := accepted_size entry accepted
  intro index inside
  let address := addressAt call.place.output.base index
  have isOutput : PermittedWrite call.place address 1 :=
    containsOffset entry.outputValid (by omega) (by decide)
  have grant := entry.grants.write view.machine view.memory address done.live.system done.live.permissions isOutput
  have raw := done.live.ram address (mapped_of_write _ _ grant.accessible)
  exact raw.trans (congrArg some (done.output bytes accepted index inside))

private theorem existsRun {call : Invocation} (entry : Entry call) :
    ∃ final steps trace, callRuns call final steps trace := by
  obtain ⟨next, trace, _, _, executed, done⟩ := executes entry
  exact ⟨⟨call.place, next⟩, trace.length, trace, rfl, done.live.registers, done.live.ram, executed.1,
    done.returnPC, rfl⟩

private theorem sameRegistrar {a b : View} (same : a.machine = b.machine)
    (left : RegistersAgree a.machine a.registers) (right : RegistersAgree b.machine b.registers) (r : Reg) :
    a.registers.reg r = b.registers.reg r := by
  have lk := left.gprs r
  have rk := right.gprs r
  rw [same] at lk
  exact Option.some.inj (lk.symm.trans rk)

private theorem actualSchedule {call final : Invocation} {steps : Nat} {trace : List Event}
    (entry : Entry call) (ran : callRuns call final steps trace) :
    trace = publicSchedule call.place := by
  obtain ⟨next, checked, _, scheduled, model, done⟩ := executes entry
  have same := Path.completed_unique entry ran.2.1 done.live.registers ran.2.2.2.2.1 done.returnPC
    ran.2.2.2.1 model.1
  exact same.2.trans scheduled

private theorem resultCorrect {call final : Invocation} {steps : Nat} {trace : List Event}
    (entry : Entry call) (ran : callRuns call final steps trace) :
    steps ≤ instructionBound call ∧ ReferenceResult call final ∧ Footprint call trace ∧
      AbiPreserved call final ∧ NoOtherEffects call final := by
  obtain ⟨placed, regs, _, path, returned, length⟩ := ran
  obtain ⟨next, checked, bound, schedule, model, done⟩ := executes entry
  obtain ⟨sameMachine, rfl⟩ := Path.completed_unique entry regs done.live.registers returned done.returnPC path model.1
  have scalar := sameRegistrar sameMachine regs done.live.registers
  have ownership : OwnsEvents (BorrowedByte call.place) [] trace := schedule.symm ▸ public_schedule_owned entry
  refine ⟨by rw [length]; exact bound, ?_, ⟨model.2.1, ownership⟩, ⟨returned, ?_⟩, ?_⟩
  · refine ⟨(scalar 10).trans done.status, ?_⟩
    intro bytes accepted
    have output := done.rawOutput entry accepted
    refine ⟨accepted_size entry accepted, ?_⟩
    intro index inside
    rw [sameMachine]
    exact output index inside
  · intro r saved
    exact (scalar r).trans (done.abi r saved)
  · unfold NoOtherEffects
    rw [sameMachine]
    exact ⟨done.live.system, model.2.2, done.live.raw⟩

private theorem tracesAgree {left right leftFinal rightFinal : Invocation}
    {leftSteps rightSteps : Nat} {leftTrace rightTrace : List Event}
    (leftEntry : Entry left) (rightEntry : Entry right) (same : PublicEq left right)
    (ranLeft : callRuns left leftFinal leftSteps leftTrace) (ranRight : callRuns right rightFinal rightSteps rightTrace) :
    leftSteps = rightSteps ∧ leftTrace = rightTrace := by
  have trace : leftTrace = rightTrace :=
    (actualSchedule leftEntry ranLeft).trans ((public_schedule_eq same).trans (actualSchedule rightEntry ranRight).symm)
  exact ⟨ranLeft.2.2.2.2.2.trans ((congrArg List.length trace).trans ranRight.2.2.2.2.2.symm), trace⟩

private theorem isolatedResult {left right leftFinal rightFinal : Invocation}
    {leftSteps rightSteps : Nat} {leftTrace rightTrace : List Event}
    (leftEntry : Entry left) (rightEntry : Entry right) (same : ProtectedEq left right)
    (ranLeft : callRuns left leftFinal leftSteps leftTrace) (ranRight : callRuns right rightFinal rightSteps rightTrace) :
    leftSteps = rightSteps ∧ leftTrace = rightTrace ∧ SameOutcome leftFinal rightFinal := by
  have publicTrace := tracesAgree leftEntry rightEntry same.public ranLeft ranRight
  have leftResult := (resultCorrect leftEntry ranLeft).2.1
  have rightResult := (resultCorrect rightEntry ranRight).2.1
  have sameReference := congrArg Except.toOption same.reference
  have status : leftFinal.start.registers.reg 10 = rightFinal.start.registers.reg 10 := by
    rw [leftResult.1, rightResult.1, sameReference]
  refine ⟨publicTrace.1, publicTrace.2, status, ?_⟩
  intro ok index inside
  have okResult := leftResult.1
  rw [ok] at okResult
  cases result : (modeledReference left).toOption with
  | none =>
    rw [result] at okResult
    exact (show (0#64 : Addr) ≠ statusValue false from by decide) okResult |>.elim
  | some bytes =>
    have rightOk : (modeledReference right).toOption = some bytes := sameReference.symm.trans result
    obtain ⟨size, rawLeft⟩ := leftResult.2 bytes result
    obtain ⟨_, rawRight⟩ := rightResult.2 bytes rightOk
    have byteValid : index < bytes.size := by rw [size, ← ranLeft.1]; exact inside
    rw [ranLeft.1, ranRight.1, rawLeft index byteValid, rawRight index byteValid]

end Snappy.UncompressBlock.RISCV64

namespace RISCV64.snappy_uncompress_block

open Snappy.UncompressBlock.RISCV64

theorem equal : SnappyProofs.Equal expected where
  terminates := fun _ entry => Snappy.UncompressBlock.RISCV64.existsRun entry
  correct := Snappy.UncompressBlock.RISCV64.resultCorrect
  publicTrace := Snappy.UncompressBlock.RISCV64.tracesAgree
  isolated := Snappy.UncompressBlock.RISCV64.isolatedResult

end RISCV64.snappy_uncompress_block
