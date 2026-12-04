import SnappyProofs.ReadLength.PublicPreamble
import SnappyProofs.ReadLength.ARM64Canonical
import SnappyProofs.ReadLength.ARM64Frame
import SnappyProofs.ReadLength.ARM64Footprint

namespace Snappy.ReadLength.ARM64

open Arm64 SnappyProofs
private theorem memoryFrame {start finish : CallState} (entry : callEntry start)
    (reference : callReference start finish) :
    ∀ a, ¬start.call.output.contains ⟨a, 1⟩ →
      finish.cpu.mem.cells a = start.cpu.mem.cells a := by
  obtain ⟨_, _, _, outValid, _, _, outSize, _⟩ := entry
  intro a outside
  unfold callReference at reference
  cases result : SnappyReference.readLength start.call.bytes with
  | none =>
    simp only [result] at reference
    rw [reference.2]
  | some resultPair =>
    obtain ⟨value, used⟩ := resultPair
    simp only [result] at reference
    have apart (j : Nat) (jSmall : j < 16) :
        a ≠ start.call.output.base + BitVec.ofNat 64 j := by
      intro eq
      apply outside
      rw [eq]
      exact containsOffset outValid (by omega) (by decide)
    rw [reference.2]
    rw [outsideWord (fun k => by
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact apart (8 + k.val) (by have fit := k.isLt; omega))]
    exact outsideWord (fun k => apart k.val (by have fit := k.isLt; omega))

private theorem read8_write8 (m : Memory) (p a : Addr) (b : BitVec 8) :
    (m.write8 a b).read8 p = (if p = a then b else m.read8 p) := by
  by_cases same : p = a
  · subst p
    simp [Memory.read8, Memory.write8]
  · simp [Memory.read8, Memory.write8, same]

private theorem samePair (left right : Memory) (a n count : Addr) :
    let l := (left.write64 a n).write64 (a + 8#64) count
    let r := (right.write64 a n).write64 (a + 8#64) count
    l.read64 a = r.read64 a ∧ l.read64 (a + 8#64) = r.read64 (a + 8#64) := by
  simp (disch := decide) [Memory.read64, Memory.write64, read8_write8, BitVec.add_assoc,
    BitVec.add_right_inj]

private theorem outcomeIndependent {a b a' b' : CallState} (outputSame : a.call.output.base = b.call.output.base)
    (results : SnappyReference.readLength a.call.bytes = SnappyReference.readLength b.call.bytes)
    (aCall : a'.call = a.call) (bCall : b'.call = b.call)
    (proofA : callReference a a') (proofB : callReference b b') :
    sameOutcome a' b' := by
  unfold callReference at proofA proofB
  dsimp only at proofA proofB
  rw [← results] at proofB
  cases result : SnappyReference.readLength a.call.bytes with
  | none =>
    simp only [result] at proofA proofB
    refine ⟨proofA.1.trans proofB.1.symm, ?_⟩
    rw [proofA.1]
    intro impossible
    exact False.elim ((by decide : (2 : Addr) ≠ 0) impossible)
  | some pair =>
    obtain ⟨n, used⟩ := pair
    simp only [result] at proofA proofB
    refine ⟨proofA.1.trans proofB.1.symm, fun _ => ?_⟩
    rw [aCall, bCall, proofA.2, proofB.2, ← outputSame]
    exact samePair a.cpu.mem b.cpu.mem a.call.output.base _ _

private theorem publicReference {a b : CallState} (same : publicEq a b) :
    SnappyReference.readLength a.call.bytes = SnappyReference.readLength b.call.bytes := by
  obtain ⟨_, _, _, _, _, header, _, _⟩ := same
  have result := congrArg SnappyReference.readLength header
  simpa only [Snappy.ReadLength.reference_take_five] using result

private theorem publicSchedule {a b : CallState} (same : publicEq a b) :
    expectedTrace a = expectedTrace b := by
  have reference := publicReference same
  obtain ⟨code, span, input, output, _, header, stack, _⟩ := same
  have schedule := congrArg (loopSchedule b.call.codeBase b.cpu.sp b.call.input.base 5 0) header
  simp only [loopSchedule_take] at schedule
  simp only [expectedTrace, code, span, input, output, stack, schedule, reference]

/-- The exact fetched ARM64 leaf satisfies the callable core contract. -/
theorem equal : SnappyProofs.Equal contract := by
  constructor
  · intro start entry
    obtain ⟨final, ran, _⟩ := callWitness entry
    exact ⟨final, _, _, ran⟩
  · intro start final steps trace entry ran
    obtain ⟨stepCount, exactTrace, result⟩ := callCanonical entry ran
    obtain ⟨_, _, _, returns, path⟩ := ran
    have frame := path.frame
    refine ⟨by rw [← stepCount]; exact expectedBound start, result,
      ⟨exactTrace.symm ▸ expectedSafe entry, memoryFrame entry result⟩,
      ⟨frame, returns⟩, ?_⟩
    have syscallTrace := congrArg State.trace frame
    have oracleIndex := congrArg State.oracleIdx frame
    have fileState := congrArg State.fs frame
    exact ⟨syscallTrace, oracleIndex, fileState⟩
  · intro left right leftFinal rightFinal leftSteps rightSteps leftTrace rightTrace
      entryLeft entryRight pub leftRun rightRun
    obtain ⟨ln, lt, _⟩ := callCanonical entryLeft leftRun
    obtain ⟨rn, rt, _⟩ := callCanonical entryRight rightRun
    have plan := publicSchedule pub
    exact ⟨ln.symm.trans ((congrArg List.length plan).trans rn), lt.trans (plan.trans rt.symm)⟩
  · intro left right leftFinal rightFinal leftSteps rightSteps leftTrace rightTrace
      entryLeft entryRight pub leftRun rightRun
    obtain ⟨ln, lt, lref⟩ := callCanonical entryLeft leftRun
    obtain ⟨rn, rt, rref⟩ := callCanonical entryRight rightRun
    have plan := publicSchedule pub
    have result := publicReference pub
    obtain ⟨_, _, _, output, _, _, _, _⟩ := pub
    have outputBase : left.call.output.base = right.call.output.base := congrArg Region.base output
    exact ⟨ln.symm.trans ((congrArg List.length plan).trans rn), lt.trans (plan.trans rt.symm),
      outcomeIndependent outputBase result leftRun.1 rightRun.1 lref rref⟩

end Snappy.ReadLength.ARM64

namespace ARM64.snappy_read_length

theorem equal : Snappy.ReadLength.ARM64.expected := Snappy.ReadLength.ARM64.equal

end ARM64.snappy_read_length
