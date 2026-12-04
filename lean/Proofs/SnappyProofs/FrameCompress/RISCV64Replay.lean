import SnappyProofs.FrameCompress.RISCV64SuccessfulReplay
import SnappyProofs.FrameCompress.RISCV64PublicRounds

noncomputable section

set_option maxRecDepth 24000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event Region containsOffset separatedPoint)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat containsSubregion)

local instance (s : Invocation) : Decidable (Refused s) := by
  unfold Refused
  infer_instance

private theorem notRefused {s : Invocation} : ¬Refused s → ProducesOutput s.place := by
  intro h
  exact ⟨Nat.le_of_not_gt (fun n => h (.inl n)), Nat.le_of_not_gt (fun n => h (.inr n))⟩

private theorem capacityReadOnly {s : Invocation} (entry : Entry rawImage s) {i : Nat} (lane : i < 8) :
    ¬Writable s.place (s.place.output.base + BitVec.ofNat 64 i) 1 := by
  let addr := s.place.output.base + BitVec.ofNat 64 i
  intro modified
  have valid := entry.valid s.place.output (by simp)
  have min := entry.outputGeometric.1
  have output : s.place.output.contains addr 1 := containsOffset valid (by omega) (by decide)
  rcases modified with stack | header | payload | scratch
  · exact separatedPoint (outputStackSeparate entry) output stack
  · have space := header.1
    have bound := space.2
    have cap := entry.outputGeometric.2
    unfold requiredCapacity at bound
    have head : (s.place.output.base + 8#64).toNat = s.place.output.base.toNat + 8 :=
      byteOffsetNat valid (offset := 8) (by omega)
    have earlier : addr.toNat = s.place.output.base.toNat + i := byteOffsetNat valid (by omega)
    have hit := header.2.1
    change (s.place.output.base + 8#64).toNat ≤ addr.toNat at hit
    rw [head, earlier] at hit
    omega
  · have bound := payload.1.2
    have cap := entry.outputGeometric.2
    have id : EthLib.Networking.Snappy.streamIdentifier.length = 10 := rfl
    unfold requiredCapacity SnappyReference.frameBound at bound
    have start : s.place.outputPayload.base.toNat = s.place.output.base.toNat + 24 :=
      byteOffsetNat valid (offset := 24) (by omega)
    have earlier : addr.toNat = s.place.output.base.toNat + i := byteOffsetNat valid (by omega)
    have hit := payload.2.1
    rw [start, earlier] at hit
    omega
  · exact separatedPoint (scratchOutputSeparate entry)
      (containsSubregion (scratchDataIn entry scratch.1) scratch.2) output

private theorem startBeforeLink {s : Invocation} (entry : Entry rawImage s) :
    s.machine.regs.get? .PC ≠ some (s.view.reg 1) := by
  intro atLink
  have eq := Option.some.inj (entry.registers.pc.symm.trans atLink)
  rw [entry.pc] at eq
  have caller := entry.continuation.2.1 s.place.wrapperCode (by simp [Placement.executable])
  exact caller (eq ▸ (show s.place.wrapperCode.contains s.place.code 1 from
    ⟨Nat.le_refl _, Nat.add_le_add_left (by decide : 1 ≤ 464) _⟩))

def observed (s : Invocation) (after : Cursor s) : Invocation :=
  ⟨s.place, after.machine, after.cpu, after.memory⟩

structure FrameReplay (s : Invocation) (after : Cursor s) (trace : List Event) : Prop where
  live : Runs s (observed s after) trace.length trace
  returnedPC : after.machine.regs.get? .PC = some (s.view.reg 1)
  effects : SystemRegistersAgree s.machine after.machine
  preservesMemory : ∀ a, ¬Writable s.place a 1 → UnchangedByte s.machine after.machine a
  result : Reference s (observed s after)
  refusal : Refused s → ∀ a, ¬s.place.fullStack.contains a 1 → UnchangedByte s.machine after.machine a
  bound : trace.length ≤ 80 + (s.place.bytes.length / 65536 + 1) * roundBudget
  statusRegister : after.cpu.reg 2#5 = s.view.reg 2#5
  restored : ∀ r ∈ preservedWords, after.cpu.reg r = s.view.reg r
  fixed : FixedRegs s.view after.cpu
  schedule : (Refused s ∧ trace = capacityTrace s.place ++ refusalTrace s.place) ∨
    (¬Refused s ∧ ∃ inside packets, ReturnedFrame s after (EthLib.Networking.Snappy.streamIdentifier ++ packets) trace ∧
      LoopSchedule s 0 34 inside packets ∧ trace = wholeSuccessTrace s.place inside)

theorem execute_frame {s : Invocation} (entry : Entry rawImage s) :
    ∃ after : Cursor s, ∃ trace, FrameReplay s after trace := by
  by_cases refused : Refused s
  · obtain ⟨after, executed, pc, status, sp, restored, fixed, memory⟩ := refuse_frame entry refused
    have finalPC : after.machine.regs.get? .PC = some (s.view.reg 1) := after.registers.pc.trans (congrArg some pc)
    have capacityRegs : readGpr after.machine 10 = some 1 := (after.registers.gprs 10).trans (congrArg some status)
    have noOutput : ¬ProducesOutput s.place := by
      intro enough
      rcases refused with small | short
      · exact (Nat.not_le_of_lt small) enough.1
      · exact (Nat.not_le_of_lt short) enough.2
    refine ⟨after, capacityTrace s.place ++ refusalTrace s.place,
      ⟨⟨rfl, rfl, executed.complete entry (startBeforeLink entry) finalPC⟩, finalPC, after.system, after.raw,
        ⟨fun i hi => after.raw _ (capacityReadOnly entry hi), .inl ⟨refused,capacityRegs⟩⟩,
        ?_, ?_, sp, restored, fixed, .inl ⟨refused,rfl⟩⟩⟩
    · intro _ addr apart
      apply after.raw
      intro changed
      rcases changed with stack | header | out | scratch
      · exact apart stack
      · exact noOutput header.1
      · exact noOutput out.1
      · exact noOutput scratch.1
    · have h := capacity_cost s.place
      have r : (refusalTrace s.place).length = 12 := rfl
      rw [List.length_append, r]
      omega
  · obtain ⟨after, trace, framed, ran, returned⟩ := succeed_frame entry (notRefused refused)
    have finalPC : after.machine.regs.get? .PC = some (s.view.reg 1) := after.registers.pc.trans (congrArg some returned.pc)
    have status : readGpr after.machine 10 = some 0 := (after.registers.gprs 10).trans (congrArg some returned.success)
    obtain ⟨inside, packets, loop, schedule, frame⟩ := returned.schedule
    refine ⟨after, trace, ⟨⟨rfl, rfl, ran.complete entry (startBeforeLink entry) finalPC⟩, finalPC, after.system,
      after.raw, ⟨fun i hi => after.raw _ (capacityReadOnly entry hi),
        .inr ⟨refused, status, framed, returned.length, returned.reference, returned.offsetHeader,
          returned.lengthHeader, returned.output⟩⟩, fun no => False.elim (refused no),
      returned.steps, returned.sp, returned.saved, returned.fixed, .inr ⟨refused, inside, packets, frame ▸ returned, loop, schedule⟩⟩⟩

theorem FrameReplay.abi {s : Invocation} {after : Cursor s} {trace : List Event}
    (ran : FrameReplay s after trace) : ABI s (observed s after) := by
  refine ⟨ran.returnedPC, ?_⟩
  intro r preserved
  have expected := after.registers.gprs r
  change readGpr after.machine r = some (s.view.reg r)
  rw [expected]
  apply congrArg some
  rcases preservedClasses preserved with (rfl | bank) | fixed
  · exact ran.statusRegister
  · exact ran.restored r bank
  · exact ran.fixed r fixed

theorem frame_public {s t : Invocation} (entryL : Entry rawImage s) (entryR : Entry rawImage t)
    (samePublic : PublicEq s t) {left : Cursor s} {right : Cursor t} {a b : List Event}
    (one : FrameReplay s left a) (two : FrameReplay t right b) :
    a = b ∧ SameOutcome (observed s left) (observed t right) := by
  have status (before : Invocation) (after : Cursor before) (trace : List Event)
      (ran : FrameReplay before after trace) :
      readGpr after.machine 10 = some (if Refused before then 1 else 0) := by
    classical
    rcases ran.result.2 with ⟨bad, r⟩ | ⟨ok, r, _⟩
    · rwa [ite_eq_left bad]
    · rwa [ite_eq_right ok]
  have refusedEq : Refused s ↔ Refused t := by unfold Refused; rw [samePublic.1]
  have statuses : readGpr left.machine 10 = readGpr right.machine 10 := by
    rw [status _ _ _ one, status _ _ _ two]
    by_cases h : Refused s
    · rw [ite_eq_left h, ite_eq_left (refusedEq.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun other => h (refusedEq.mpr other))]
  have pcEq : left.machine.regs.get? .PC = right.machine.regs.get? .PC := by
    rw [one.returnedPC, two.returnedPC, samePublic.2]
  rcases one.schedule with ⟨refused, refusalPath⟩ | ⟨success, loops, packets, frame, loop, full⟩
  · have rightFails := refusedEq.mp refused
    match two.schedule with
    | .inr ⟨other, _⟩ => exact False.elim (other rightFails)
    | .inl ⟨_, other⟩ =>
      refine ⟨by rw [refusalPath, other, samePublic.1], statuses, pcEq, ?_⟩
      intro impossible
      have bad := status _ _ _ one
      classical
      rw [ite_eq_left refused] at bad
      change readGpr left.machine 10 = some 0 at impossible
      rw [bad] at impossible
      exact False.elim ((by decide : (1#64 : Addr) ≠ 0#64) (Option.some.inj impossible))
  · match two.schedule with
    | .inl ⟨other, _⟩ => exact False.elim (success (refusedEq.mpr other))
    | .inr ⟨_, otherLoop, otherPackets, otherFrame, otherTrace, otherFull⟩ =>
      obtain ⟨steps, bytes⟩ := loop_public entryL entryR samePublic.1 loop otherTrace
      refine ⟨by rw [full, otherFull, samePublic.1, steps], statuses, pcEq, ?_⟩
      intro _
      refine ⟨EthLib.Networking.Snappy.streamIdentifier ++ packets, frame.lengthHeader,
        ?_, frame.output, ?_⟩
      · rw [bytes]
        exact otherFrame.lengthHeader
      · rw [bytes]
        exact otherFrame.output

end Snappy.FrameCompress.RISCV64
