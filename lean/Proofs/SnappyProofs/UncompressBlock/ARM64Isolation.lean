import SnappyProofs.UncompressBlock.ARM64OwnedTrace

namespace Snappy.UncompressBlock.ARM64

open Arm64

/-- The loader and caller fix machine state, executable images and borrowed
input bytes. Old output contents and every unrelated allocation may vary. -/
structure ProtectedEqual (left right : State) : Prop where
  core : { left with mem := right.mem } = right
  bytes : ∀ address, InputByte left address ∨ ExecutableByte left address →
    left.mem.read8 address = right.mem.read8 address

theorem ProtectedEqual.sourceSpan {left right : State} (same : ProtectedEqual left right) :
    sourceSpan left = sourceSpan right := by
  have eq := congrArg Snappy.UncompressBlock.ARM64.sourceSpan same.core
  exact eq

theorem ProtectedEqual.outputSpan {left right : State} (same : ProtectedEqual left right) :
    outputSpan left = outputSpan right := by
  have eq := congrArg Snappy.UncompressBlock.ARM64.outputSpan same.core
  exact eq

theorem ProtectedEqual.pc {left right : State} (same : ProtectedEqual left right) : left.pc = right.pc :=
  by
    have eq := congrArg State.pc same.core
    exact eq

theorem ProtectedEqual.link {left right : State} (same : ProtectedEqual left right) :
    left.readReg64 (.gpr 30) = right.readReg64 (.gpr 30) := by
  have eq := congrArg (fun state : State => state.readReg64 (.gpr 30)) same.core
  exact eq

private theorem ProtectedEqual.spanWord {left right : State} (same : ProtectedEqual left right)
    (base : Address) (owned : ∀ lane < 8, InputByte left (base + BitVec.ofNat 64 lane)) :
    left.mem.read64 base = right.mem.read64 base :=
  readSized_eq_of_lanes .X64 false (fun lane valid => same.bytes _ (.inl (owned lane valid)))

private theorem span_word (base : Address) (lane : Nat) (inside : lane < 8) :
    Region base 16 (base + 8#64 + BitVec.ofNat 64 lane) := by
  refine ⟨8 + lane, by omega, ?_⟩
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem ProtectedEqual.sourceBase {left right : State} (same : ProtectedEqual left right) :
    sourceBase left = sourceBase right := by
  unfold Snappy.UncompressBlock.ARM64.sourceBase
  rw [← same.sourceSpan]
  exact same.spanWord _ (fun lane valid => .inl ⟨lane, by omega, rfl⟩)

theorem ProtectedEqual.sourceSize {left right : State} (same : ProtectedEqual left right) :
    sourceSize left = sourceSize right := by
  unfold Snappy.UncompressBlock.ARM64.sourceSize
  rw [← same.sourceSpan]
  exact congrArg BitVec.toNat (same.spanWord _ (fun lane valid => .inl (span_word _ lane valid)))

theorem ProtectedEqual.outputBase {left right : State} (same : ProtectedEqual left right) :
    outputBase left = outputBase right := by
  unfold Snappy.UncompressBlock.ARM64.outputBase
  rw [← same.outputSpan]
  exact same.spanWord _ (fun lane valid => .inr (.inl ⟨lane, by omega, rfl⟩))

theorem ProtectedEqual.outputSize {left right : State} (same : ProtectedEqual left right) :
    outputSize left = outputSize right := by
  unfold Snappy.UncompressBlock.ARM64.outputSize
  rw [← same.outputSpan]
  exact congrArg BitVec.toNat (same.spanWord _ (fun lane valid => .inr (.inl (span_word _ lane valid))))

theorem ProtectedEqual.input {left right : State} (same : ProtectedEqual left right) (address : Address) :
    InputByte left address ↔ InputByte right address := by
  unfold InputByte SourceHeaderByte OutputHeaderByte SourceByte
  rw [same.sourceSpan, same.outputSpan, same.sourceBase, same.sourceSize]

theorem ProtectedEqual.output {left right : State} (same : ProtectedEqual left right) (address : Address) :
    OutputByte left address ↔ OutputByte right address := by
  unfold OutputByte
  rw [same.outputBase, same.outputSize]

theorem ProtectedEqual.executable {left right : State} (same : ProtectedEqual left right) (address : Address) :
    ExecutableByte left address ↔ ExecutableByte right address := by
  unfold ExecutableByte CodeByte LinkByte
  rw [same.pc, same.link]

theorem ProtectedEqual.reference {left right : State} (same : ProtectedEqual left right) :
    reference left = reference right := by
  unfold Snappy.UncompressBlock.ARM64.reference sourceBytes
  rw [same.outputSize, same.sourceSize]
  congr 1
  apply List.map_congr_left
  intro index inside
  rw [List.mem_range] at inside
  have cell := same.bytes (Snappy.UncompressBlock.ARM64.sourceBase left + BitVec.ofNat 64 index)
    (.inl (.inr (.inr ⟨index, by simpa only [same.sourceSize] using inside, rfl⟩)))
  rw [← same.sourceBase, cell]

theorem ProtectedEqual.restricted {left right : State} (same : ProtectedEqual left right) :
    restrictedState left = restrictedState right := by
  have memory : restrictedMemory left = restrictedMemory right := by
    apply Memory.ext
    funext address
    have readable := same.input address
    have writable := same.output address
    have runnable := same.executable address
    have sensitive : (InputByte left address ∨ ExecutableByte left address) ↔
        InputByte right address ∨ ExecutableByte right address := or_congr readable runnable
    classical
    have content : (if InputByte left address ∨ ExecutableByte left address then left.mem.read8 address else 0) =
        (if InputByte right address ∨ ExecutableByte right address then right.mem.read8 address else 0) := by
      by_cases usable : InputByte left address ∨ ExecutableByte left address
      · rw [ite_eq_left usable, ite_eq_left (sensitive.mp usable), same.bytes _ usable]
      · rw [ite_eq_right usable, ite_eq_right (fun other => usable (sensitive.mpr other))]
    exact restricted_cells_equal left right address readable writable runnable content
  unfold restrictedState
  rw [memory]
  exact congrArg (fun state : State => { state with mem := restrictedMemory right }) same.core

def SameObservedOutcome (left right leftFinal rightFinal : State) : Prop :=
  leftFinal.readReg64 (.gpr 0) = rightFinal.readReg64 (.gpr 0) ∧
  (leftFinal.readReg64 (.gpr 0) = 0 → ∀ index < outputSize left,
    leftFinal.mem.read8 (outputBase left + BitVec.ofNat 64 index) =
      rightFinal.mem.read8 (outputBase right + BitVec.ofNat 64 index))

private theorem returned_output_size {initial : State} {output : ByteArray}
    (decoded : reference initial = .ok output) : output.size = outputSize initial := by
  unfold reference SnappyReference.uncompressBlock at decoded
  cases h : EthLib.Networking.Snappy.decompressElements (outputSize initial) (sourceBytes initial)
      ByteArray.empty (sourceBytes initial).length with
  | error error => simp [h, Except.mapError, bind, Except.bind] at decoded
  | ok result =>
    by_cases full : result.size = outputSize initial
    · have same : result = output := by simpa [h, Except.mapError, bind, Except.bind, full] using decoded
      exact same.symm ▸ full
    · simp [h, Except.mapError, bind, Except.bind, full] at decoded

theorem completed_output_agrees {left right leftFinal rightFinal : State}
    {leftSteps rightSteps : Nat} {leftTrace rightTrace : List Access}
    (leftEntry : CallEntry left) (rightEntry : CallEntry right)
    (same : ProtectedEqual left right)
    (leftRun : CompletedRun left leftFinal leftSteps leftTrace)
    (rightRun : CompletedRun right rightFinal rightSteps rightTrace) :
    SameObservedOutcome left right leftFinal rightFinal := by
  have leftResult := (completed_correct leftEntry leftRun).2.1.2.2.2.2
  have rightResult := (completed_correct rightEntry rightRun).2.1.2.2.2.2
  rw [← same.reference] at rightResult
  cases result : reference left with
  | error error =>
    rw [result] at leftResult rightResult
    exact ⟨leftResult.trans rightResult.symm, fun good => by rw [leftResult] at good; cases good⟩
  | ok bytes =>
    rw [result] at leftResult rightResult
    have size := returned_output_size result
    refine ⟨leftResult.1.trans rightResult.1.symm, fun _ index valid => ?_⟩
    have within : index < bytes.size := by rwa [size]
    exact (leftResult.2.1 index within).trans (rightResult.2.1 index within).symm

/-- Effects in unrelated memory and arbitrary pre-call output values leave
the returned result and complete architectural trace unchanged. -/
theorem completed_isolated {left right leftFinal rightFinal : State}
    {leftSteps rightSteps : Nat} {leftTrace rightTrace : List Access}
    (leftEntry : CallEntry left) (rightEntry : CallEntry right)
    (same : ProtectedEqual left right)
    (leftRun : CompletedRun left leftFinal leftSteps leftTrace)
    (rightRun : CompletedRun right rightFinal rightSteps rightTrace) :
    leftSteps = rightSteps ∧ leftTrace = rightTrace ∧ SameObservedOutcome left right leftFinal rightFinal := by
  let seed := restrictedState left
  obtain ⟨shadow, steps, trace, run, _, result, _⟩ := complete_execution (restricted_entry leftEntry)
  have checked : CheckedTrace seed.pc steps trace seed shadow := run.1.checked result.2.1
  obtain ⟨liftedLeft, ranLeft, relationLeft⟩ := checked.lift (restricted_refines leftEntry) result.2.1
  have rightRefines : StateRefines seed right := by
    change StateRefines (restrictedState left) right
    rw [same.restricted]
    exact restricted_refines rightEntry
  obtain ⟨liftedRight, ranRight, relationRight⟩ := checked.lift rightRefines result.2.1
  have shadowPC : shadow.pc = left.readReg64 (.gpr 30) := run.2
  have liftLeftPC : liftedLeft.pc = left.readReg64 (.gpr 30) :=
    (congrArg State.pc relationLeft.core).symm.trans shadowPC
  have liftRightPC : liftedRight.pc = right.readReg64 (.gpr 30) :=
    (congrArg State.pc relationRight.core).symm.trans (shadowPC.trans same.link)
  have leftOut : ¬ CodeByte left leftFinal.pc := by rw [leftRun.2]; exact leftEntry.linkOutside
  have liftLeftOut : ¬ CodeByte left liftedLeft.pc := by rw [liftLeftPC]; exact leftEntry.linkOutside
  have rightOut : ¬ CodeByte right rightFinal.pc := by rw [rightRun.2]; exact rightEntry.linkOutside
  have liftRightOut : ¬ CodeByte right liftedRight.pc := by rw [liftRightPC]; exact rightEntry.linkOutside
  obtain ⟨_, leftCount, leftAccesses⟩ := leftRun.1.completedUnique ranLeft leftOut liftLeftOut
  change TracedSteps left.pc steps trace right liftedRight at ranRight
  rw [same.pc] at ranRight
  obtain ⟨_, rightCount, rightAccesses⟩ := rightRun.1.completedUnique ranRight rightOut liftRightOut
  exact ⟨leftCount.trans rightCount.symm, leftAccesses.trans rightAccesses.symm,
    completed_output_agrees leftEntry rightEntry same leftRun rightRun⟩

end Snappy.UncompressBlock.ARM64
