import SnappyProofs.Compress.RISCV64Footprint

noncomputable section

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

namespace Snappy.Compress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Region)

theorem placementCodeGeometry {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (layout : RawLayout raw) : CodeGeometry raw start.place := by
  have wrapper := entry.valid _ (List.mem_append_left _ (wrapperListed (start := start) (image := raw)))
  have sizing := sizeCodeValid entry
  have encoder := codeInside entry
  have apart := entry.separate
  change (start.place.code.toNat + 220 ≤ 2 ^ 64) at wrapper
  change ((sizeBase start.place.code).toNat + 64 ≤ 2 ^ 64) at sizing
  change ((encoderBase start.place.code).toNat + raw.extent ≤ 2 ^ 64) at encoder
  change [start.place.wrapperPC, start.place.sizePC, start.place.rawPC raw, start.place.input,
    start.place.output, start.place.scratch, start.place.fullStack].Pairwise Region.disjoint at apart
  have first := (List.pairwise_cons.mp apart).1
  have second := (List.pairwise_cons.mp (List.pairwise_cons.mp apart).2).1
  refine ⟨layout.wellFormed, ?_, ?_, ?_, first _ (by simp), first _ (by simp), second _ (by simp)⟩
  · change start.place.code.toNat + 218 ≤ 2 ^ 64
    omega
  · change (sizeBase start.place.code).toNat + 62 ≤ 2 ^ 64
    omega
  · change (encoderBase start.place.code).toNat + raw.pcExtent ≤ 2 ^ 64
    exact Nat.le_trans (Nat.add_le_add_left (Nat.sub_le _ _) _) encoder

theorem terminalOutside {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) :
    Outside raw start.place (start.view.reg 1) := by
  have nowrap := entry.continuation.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro located
    apply nowrap start.place.wrapperCode wrapperListed
    have inside := located.2
    change (start.view.reg 1).toNat + 1 ≤ start.place.code.toNat + 218 at inside
    exact ⟨located.1, by change (start.view.reg 1).toNat + 1 ≤ start.place.code.toNat + 220; omega⟩
  · intro located
    apply nowrap start.place.sizeCode sizeListed
    have inside := located.2
    change (start.view.reg 1).toNat + 1 ≤ (sizeBase start.place.code).toNat + 62 at inside
    exact ⟨located.1, by change (start.view.reg 1).toNat + 1 ≤ (sizeBase start.place.code).toNat + 64; omega⟩
  · intro located
    apply nowrap (start.place.rawCode raw) rawListed
    exact ⟨located.1, Nat.le_trans located.2 (Nat.add_le_add_left (Nat.sub_le _ _) _)⟩

theorem exactMachineABI {start : Invocation} (after : Cursor start) (pc : after.cpu.pc = start.view.reg 1)
    (saved : ∀ r, Encoder.Preserved r → after.cpu.reg r = start.view.reg r) :
    ABI start (start.withMachine after.machine) :=
  ⟨after.registers.pc.trans (congrArg some pc), fun r h => (after.registers.gprs r).trans (congrArg some (saved r h))⟩

structure ExecutionCertificate (start : Invocation) (raw : Encoder.Image)
    (after : Cursor start) (trace : List Event) : Prop where
  run : Runs raw start (start.withMachine after.machine) trace.length trace
  bounded : trace.length ≤ instructionBound start
  reference : Reference start (start.withMachine after.machine)
  footprint : Footprint raw start (start.withMachine after.machine) trace
  abi : ABI start (start.withMachine after.machine)

theorem canonical {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (layout : RawLayout raw) (verified : Encoder.Verified raw) : ∃ after trace, ExecutionCertificate start raw after trace := by
  by_cases success : ProducesOutput start.place
  · obtain ⟨after, serialized, trace, actual⟩ := successExecution entry layout verified success
    have abi := exactMachineABI after actual.result.pc actual.result.abi
    exact ⟨after, trace, ⟨⟨rfl, abi.1, rfl, actual.path⟩, actual.bound,
      successfulReference success actual, completedFootprint entry after (scopedSuccess entry success actual), abi⟩⟩
  · obtain ⟨after, path, pc, status, saved, unchanged⟩ := refusedRun entry success
    have abi := exactMachineABI after pc saved
    have maxSteps := refusalTrace_length start.place
    refine ⟨after, knownRefusalTrace start.place, ⟨⟨rfl, abi.1, rfl, path⟩, ?_,
      refusedReference success status unchanged, completedFootprint entry after (scopedRefusal entry), abi⟩⟩
    unfold instructionBound
    omega

theorem completedUnique {start finish₁ finish₂ : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (layout : RawLayout raw) {steps₁ steps₂ : Nat} {trace₁ trace₂ : List Event}
    (a : Runs raw start finish₁ steps₁ trace₁) (b : Runs raw start finish₂ steps₂ trace₂) :
    finish₁ = finish₂ ∧ steps₁ = steps₂ ∧ trace₁ = trace₂ := by
  obtain ⟨machine, trace⟩ := a.2.2.2.deterministic
    (placementCodeGeometry entry layout) (terminalOutside entry) b.2.2.2 a.2.1 b.2.1
  exact ⟨a.1.trans ((congrArg start.withMachine machine).trans b.1.symm),
    a.2.2.1.symm.trans ((congrArg List.length trace).trans b.2.2.1), trace⟩

theorem publicCanonical {left right : Invocation} {raw : Encoder.Image}
    (l : Entry raw left) (r : Entry raw right) (layout : RawLayout raw) (verified : Encoder.Verified raw)
    (publicView : PublicEq left right) :
    ∃ leftFinal rightFinal trace, Runs raw left leftFinal trace.length trace ∧ Runs raw right rightFinal trace.length trace ∧
      SameOutcome leftFinal rightFinal := by
  obtain ⟨same, link⟩ := publicView
  by_cases emits : ProducesOutput left.place
  · have emitsRight : ProducesOutput right.place := same ▸ emits
    obtain ⟨leftEnd, bytes, leftTrace, a⟩ := successExecution l layout verified emits
    obtain ⟨rightEnd, out, rightTrace, b⟩ := successExecution r layout verified emitsRight
    obtain ⟨_, _, loopA, ranA, scheduledA⟩ := a.callLoop
    obtain ⟨_, _, loopB, ranB, scheduledB⟩ := b.callLoop
    obtain ⟨schedulesAgree, contents⟩ := loopPublic same verified ranA ranB
    have both : leftTrace = rightTrace := by rw [scheduledA, scheduledB, same, schedulesAgree]
    have leftPC := leftEnd.registers.pc.trans (congrArg some a.result.pc)
    have rightPC := rightEnd.registers.pc.trans (congrArg some b.result.pc)
    have leftStatus := (leftEnd.registers.gprs 10).trans (congrArg some a.result.status)
    have rightStatus := (rightEnd.registers.gprs 10).trans (congrArg some b.result.status)
    refine ⟨left.withMachine leftEnd.machine, right.withMachine rightEnd.machine, leftTrace, ⟨rfl, leftPC, rfl, a.path⟩,
      ⟨rfl, rightPC, rfl, both.symm ▸ b.path⟩, leftStatus.trans rightStatus.symm,
      leftPC.trans ((congrArg some link).trans rightPC.symm), ?_⟩
    intro _
    have sameBytes : outputBytes left.place bytes = outputBytes right.place out := by rw [same, contents]
    exact ⟨outputBytes left.place bytes, a.result.words.2, sameBytes.symm ▸ b.result.words.2,
      a.result.bytes, sameBytes.symm ▸ b.result.bytes⟩
  · have emitsRight : ¬ProducesOutput right.place := same ▸ emits
    obtain ⟨leftEnd, a, leftReturned, leftValue, _, _⟩ := refusedRun l emits
    obtain ⟨rightEnd, b, rightReturned, rightValue, _, _⟩ := refusedRun r emitsRight
    have leftPC := leftEnd.registers.pc.trans (congrArg some leftReturned)
    have rightPC := rightEnd.registers.pc.trans (congrArg some rightReturned)
    have leftStatus := (leftEnd.registers.gprs 10).trans (congrArg some leftValue)
    have rightStatus := (rightEnd.registers.gprs 10).trans (congrArg some rightValue)
    have trace : knownRefusalTrace left.place = knownRefusalTrace right.place := congrArg knownRefusalTrace same
    refine ⟨left.withMachine leftEnd.machine, right.withMachine rightEnd.machine, knownRefusalTrace left.place,
      ⟨rfl, leftPC, rfl, a⟩, ⟨rfl, rightPC, rfl, trace.symm ▸ b⟩, ?_,
      leftPC.trans ((congrArg some link).trans rightPC.symm), ?_⟩
    · exact leftStatus.trans (same.symm ▸ rightStatus).symm
    · intro impossible
      change readGpr leftEnd.machine 10 = some 0 at impossible
      have no := Option.some.inj (leftStatus.symm.trans impossible)
      split at no <;> contradiction

theorem completedPublic {left right leftFinal rightFinal : Invocation} {raw : Encoder.Image}
    {aCount bCount : Nat} {aTrace bTrace : List Event}
    (l : Entry raw left) (r : Entry raw right) (layout : RawLayout raw) (verified : Encoder.Verified raw)
    (publicView : PublicEq left right)
    (a : Runs raw left leftFinal aCount aTrace) (b : Runs raw right rightFinal bCount bTrace) :
    aCount = bCount ∧ aTrace = bTrace ∧ SameOutcome leftFinal rightFinal := by
  obtain ⟨one, two, trace, ordinaryA, ordinaryB, result⟩ := publicCanonical l r layout verified publicView
  obtain ⟨lhs, leftSteps, leftTrace⟩ := completedUnique l layout a ordinaryA
  obtain ⟨rhs, rightSteps, rightTrace⟩ := completedUnique r layout b ordinaryB
  exact ⟨leftSteps.trans rightSteps.symm, leftTrace.trans rightTrace.symm, lhs.symm ▸ rhs.symm ▸ result⟩

theorem equalFor {raw : Encoder.Image} (layout : RawLayout raw) (verified : Encoder.Verified raw) :
    SnappyProofs.Equal (expectedFor raw) := by
  constructor
  · intro start entry
    obtain ⟨after, trace, checked⟩ := canonical entry layout verified
    exact ⟨start.withMachine after.machine, trace.length, trace, checked.run⟩
  · intro start final count trace entry actual
    obtain ⟨after, canonicalTrace, checked⟩ := canonical entry layout verified
    obtain ⟨same, steps, events⟩ := completedUnique entry layout actual checked.run
    cases same
    cases steps
    cases events
    exact ⟨checked.bounded, checked.reference, checked.footprint, checked.abi, after.system⟩
  · intro left right lFinal rFinal lCount rCount lTrace rTrace l r publicInfo a b
    obtain ⟨count, events, _⟩ := completedPublic l r layout verified publicInfo a b
    exact ⟨count, events⟩
  · intro left right lFinal rFinal lCount rCount lTrace rTrace l r protectedView a b
    exact completedPublic l r layout verified protectedView a b

end Snappy.Compress.RISCV64
