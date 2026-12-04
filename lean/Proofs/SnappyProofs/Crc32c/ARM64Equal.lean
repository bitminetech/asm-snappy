import SnappyProofs.Crc32c.ARM64Expected

namespace Snappy.Crc32c.ARM64

open Arm64

private theorem call_footprint {s final : State} {bytes : ByteArray} {trace : List Event}
    (entry : CallInput s bytes) (result : CallResult s final bytes trace) :
    Footprint s final trace := by
  have grant : ∀ e ∈ trace, EventWithin s e := by
    intro e member
    rw [result.schedule] at member
    exact observed_grants entry member
  refine ⟨fun addr outside => memory_frame result outside, grant, ?_, ?_, ?_⟩
  · intro e member access foreign address fetched elsewhere
    exact (foreign address elsewhere).1 (.inl ((grant e member).code address fetched))
  · intro e member read inReads access foreign address loaded elsewhere
    exact (foreign address elsewhere).1 ((grant e member).reads read inReads address loaded)
  · intro e member write inWrites access foreign address stored elsewhere
    exact foreign address elsewhere ((grant e member).writes write inWrites address stored)

theorem contract_equal : SnappyProofs.Equal expected := by
  constructor
  · intro s entry
    obtain ⟨bytes, ready⟩ := entry.1
    obtain ⟨final, trace, result⟩ := call ready
    exact ⟨final, trace.length, trace, rfl, result.ran⟩
  · intro s final steps trace entry run
    obtain ⟨bytes, ready⟩ := entry.1
    obtain ⟨canonical, observed, result⟩ := call ready
    obtain ⟨sameFinal, sameTrace⟩ := run.2.deterministic result.ran
    subst canonical
    subst observed
    have traceEq := congrArg State.trace result.frame
    have filesystemEq := congrArg State.fs result.frame
    have oracleEq := congrArg State.oracleIdx result.frame
    refine ⟨?_, ⟨result.retval, ?_⟩, call_footprint ready result,
      ⟨result.frame, result.link, result.status⟩,
      ⟨traceEq, filesystemEq, oracleEq⟩⟩
    · change steps ≤ 8 * (count s).toNat + 14
      rw [run.1, result.count, ready.extent]
      exact Nat.le_refl _
    · intro input allowed
      obtain ⟨same, obs, forInput⟩ := call allowed
      exact (run.2.deterministic forInput.ran).1.symm ▸ forInput.mem
  · intro a b af bf ac bc atr btr ae be view ap bp
    obtain ⟨left, leftInput⟩ := ae.1
    obtain ⟨right, rightInput⟩ := be.1
    obtain ⟨actualLeft, traceLeft, lr⟩ := call leftInput
    obtain ⟨actualRight, traceRight, rr⟩ := call rightInput
    have leftTrace := (ap.2.deterministic lr.ran).2
    have rightTrace := (bp.2.deterministic rr.ran).2
    have matchTrace : atr = btr := by
      rw [leftTrace, rightTrace, lr.schedule, rr.schedule, public_schedule leftInput rightInput view]
    exact ⟨ap.1.trans (congrArg List.length matchTrace) |>.trans bp.1.symm, matchTrace⟩
  · intro a b af bf ac bc atr btr ae be fixed ap bp
    obtain ⟨left, leftInput⟩ := ae.1
    obtain ⟨right, rightInput⟩ := be.1
    obtain ⟨actualLeft, traceLeft, lr⟩ := call leftInput
    obtain ⟨actualRight, traceRight, rr⟩ := call rightInput
    obtain ⟨leftFinal, leftTrace⟩ := ap.2.deterministic lr.ran
    obtain ⟨rightFinal, rightTrace⟩ := bp.2.deterministic rr.ran
    subst actualLeft
    subst actualRight
    have matchTrace : atr = btr := by
      rw [leftTrace, rightTrace, lr.schedule, rr.schedule, public_schedule leftInput rightInput fixed.view]
    have sameInput := public_inputs leftInput rightInput fixed.view
    have outLeft : output af = output a := lr.outputPtr
    have outRight : output bf = output b := rr.outputPtr
    refine ⟨ap.1.trans (congrArg List.length matchTrace) |>.trans bp.1.symm, matchTrace,
      lr.retval.trans rr.retval.symm, lr.link.trans (fixed.view.link.trans rr.link.symm),
      lr.status.trans rr.status.symm, outLeft.trans (fixed.view.dest.trans outRight.symm), ?_⟩
    rw [outLeft, outRight, lr.mem, rr.mem, SnappyProofs.ARM64Memory.write64_read64_same,
      SnappyProofs.ARM64Memory.write64_read64_same, sameInput]

end Snappy.Crc32c.ARM64

theorem ARM64.snappy_crc32c.equal :
    SnappyProofs.Equal Snappy.Crc32c.ARM64.expected :=
  Snappy.Crc32c.ARM64.contract_equal

#print axioms ARM64.snappy_crc32c.equal
