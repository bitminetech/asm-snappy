import SnappyProofs.CompressBlock.ARM64Call
import SnappyProofs.CompressBlock.ARM64OutputWrites
import SnappyProofs.CompressBlock.ARM64RecordedPath

namespace Snappy.CompressBlock.ARM64

open Arm64

private theorem Invocation.drop_retirement {base : Addr} {s m t : State} {op : Instr}
    {count : Nat} {trace : List Access}
    (retired : Retirement base op s m) (nonret : ∀ r, op ≠ .ret r)
    (run : Invocation base s t count trace) :
    ∃ k log, Invocation base m t k log ∧ count = k + 1 ∧ trace = observation s m op ++ log := by
  cases run with
  | returned last => exact (nonret .lr (retired.unique last).1).elim
  | executed first _ tail =>
    obtain ⟨rfl, rfl⟩ := retired.unique first
    exact ⟨_, _, tail, rfl, rfl⟩

private def cannotReturn : Instr → Bool
  | .ret _ => false
  | _ => true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem first_sites_continue : ∀ i : Fin Image.arm64Words.length,
    (if i.val < 2 then (decode Image.arm64Words[i]).any cannotReturn else true) = true := by
  decide +kernel

private theorem Retirement.notReturnAtLoad {base : Addr} {s t : State} {op : Instr}
    (retired : Retirement base op s t) (early : retired.index.val < 2) : ∀ r, op ≠ .ret r := by
  intro r eq
  subst op
  have h := first_sites_continue retired.index
  rw [ite_eq_left early, retired.opcode] at h
  contradiction

private theorem CallEntry.loadedSuffix {base : Addr} {s final : State} {count : Nat} {trace : List Access}
    (entry : TightCallEntry base s) (run : Invocation base s final count trace) :
    ∃ k pre rest, Invocation base (inputReady s) final k rest ∧ count = k + 2 ∧ trace = pre ++ rest := by
  have entryRun : (inputReady s).status = .Running := entry.running
  have startup := load_steps entry.image entry.running entry.pc entry.descriptor entry.length entry.cursorRead
  obtain ⟨middle, head, last⟩ := CountedSteps.split_two startup
  have midLive : middle.status = .Running := by
    cases last with
    | exec _ running _ _ _ => exact running
  obtain ⟨firstOp, ⟨first⟩⟩ := head.record midLive
  obtain ⟨secondOp, ⟨second⟩⟩ := last.record entryRun
  let zeroSite : Fin Image.arm64Words.length := ⟨0, by rw [Image.arm64_size]; decide⟩
  have here : s.pc = base + BitVec.ofNat 64 (4 * zeroSite.val) := by simpa [zeroSite] using entry.pc
  have firstIndex : first.index = zeroSite :=
    linked_site_unique base first.index zeroSite (first.pc.symm.trans here)
  obtain ⟨midCount, tailLog, tail, countEq, logEq⟩ :=
    run.drop_retirement first (first.notReturnAtLoad (by rw [firstIndex]; decide))
  have afterFirst : nextPC s firstOp = base + 4#64 := by
    have opcode := first.opcode
    rw [firstIndex] at opcode
    have instruction : firstOp = .ldp .W64 false .x3 .x4 (.Offset .x0 0) :=
      Option.some.inj (opcode.symm.trans (by decide +kernel))
    rw [instruction]
    simp [nextPC, entry.pc]
  let oneSite : Fin Image.arm64Words.length := ⟨1, by rw [Image.arm64_size]; decide⟩
  have secondIndex : second.index = oneSite :=
    linked_site_unique base second.index oneSite (second.pc.symm.trans (first.nextPC.trans afterFirst))
  obtain ⟨k, rest, suffix, counted, accesses⟩ :=
    tail.drop_retirement second (second.notReturnAtLoad (by rw [secondIndex]; decide))
  refine ⟨k, observation s middle firstOp ++ observation middle (inputReady s) secondOp,
    rest, suffix, ?_, ?_⟩
  · omega
  · rw [logEq, accesses, List.append_assoc]

private theorem retirementBudgetFits {n : Nat} (fit : n ≤ 65536) : 8 * retirementBound n < 2 ^ 64 := by
  have linear : 76 + 31 * n ≤ 76 + 31 * 65536 := by omega
  have nonlinear := Nat.mul_le_mul linear fit
  unfold retirementBound
  omega

/-- Every output store in the actual ARM64 invocation is within the
exact bytes observed by the EthLib decoder. -/
theorem CallResult.tight_output_footprint {base : Addr} {s final : State} {bytes : ByteArray}
    {count : Nat} {trace : List Access} (entry : TightCallEntry base s)
    (result : CallResult base s final bytes count trace) :
    ∃ k pre rest writes, trace = pre ++ rest ∧
      ActualOutput base (inputReady s) final k rest writes ∧
      ContainsOutput (callOutput s) bytes.size writes ∧ CoversOutput (callOutput s) bytes.size writes := by
  obtain ⟨k, pre, rest, invited, countEq, logEq⟩ := entry.loadedSuffix result.runs
  obtain ⟨writes, output⟩ := invited.outputWrites
  let first : Fin Image.arm64Words.length := ⟨2, by rw [Image.arm64_size]; decide⟩
  have initialized : (inputReady s).pc = base + BitVec.ofNat 64 (4 * first.val) := by
    simp [inputReady, descriptor, State.advancePC, State.writeReg64, entry.pc, BitVec.add_assoc, first]
  have later (i : Fin Image.arm64Words.length)
      (pc : (inputReady s).pc = base + BitVec.ofNat 64 (4 * i.val)) : 2 ≤ i.val := by
    rw [linked_site_unique base i first (pc.symm.trans initialized)]
    decide
  obtain ⟨written, cost, advanced, footprint, covers⟩ := output.contiguous later
  have fits : written < 2 ^ 64 := by
    have countFits := result.bound
    have max := retirementBudgetFits entry.count
    omega
  have outputFits : bytes.size < 2 ^ 64 := by
    have ref := result.reference.1
    rw [callInput_size] at ref
    have small := entry.count
    unfold SnappyReference.blockBound at ref
    omega
  have same : (inputReady s).readReg64 .x5 = callOutput s := rfl
  rw [same] at advanced footprint covers
  have equal := congrArg BitVec.toNat ((BitVec.add_right_inj (callOutput s)).mp
    (advanced.symm.trans result.outputRegister))
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt outputFits] at equal
  rw [equal] at footprint covers
  exact ⟨k, pre, rest, writes, logEq, output, footprint, covers⟩
theorem CallResult.tight_output_written {base : Addr} {s t : State} {bytes : ByteArray}
    {count : Nat} {trace : List Access} (entry : TightCallEntry base s)
    (result : CallResult base s t bytes count trace) {i : Nat} (hi : i < bytes.size) :
    ∃ event ∈ trace, event.Writes (callOutput s + BitVec.ofNat 64 i) := by
  obtain ⟨_, _, _, _, splitTrace, actual, _, covers⟩ := result.tight_output_footprint entry
  obtain ⟨event, present, writes⟩ := covers i hi
  rw [splitTrace]
  exact ⟨event, List.mem_append_right _ (actual.in_trace present), writes⟩


theorem CallResult.output_written {base : Addr} {s t : State} {bytes : ByteArray}
    {count : Nat} {trace : List Access} (entry : CallEntry base s)
    (result : CallResult base s t bytes count trace) {i : Nat} (hi : i < bytes.size) :
    ∃ event ∈ trace, event.Writes (callOutput s + BitVec.ofNat 64 i) :=
  result.tight_output_written entry.tight hi

end Snappy.CompressBlock.ARM64
