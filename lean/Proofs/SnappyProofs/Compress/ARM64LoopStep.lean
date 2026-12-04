import SnappyProofs.Compress.ARM64LoopArgs
import SnappyProofs.Compress.ARM64Environment

namespace Snappy.Compress.ARM64

open Arm64
open Snappy.CompressBlock.ARM64
  (TightCallEntry CallResult callInput callCount callOutput tightOutput retirementBound Invocation.abi)

def chunkBound : Nat := retirementBound 65536 + 14

theorem retirement_mono {n : Nat} (fits : n ≤ 65536) : retirementBound n ≤ retirementBound 65536 := by
  have compare : 76 + 31 * n ≤ 76 + 31 * 65536 := by omega
  have product := Nat.mul_le_mul compare fits
  unfold retirementBound
  omega

theorem gate_fields {start : Invocation} {state tested : State} {consumed count : Nat}
    {encoded : List UInt8} (before : LoopState start state consumed encoded)
    (pc : tested.pc = start.cpu.pc + 180#64)
    (len : (tested.readReg64 .x9).toNat = count)
    (mem : tested.mem = state.mem) (sp : tested.sp = state.sp) (status : tested.status = state.status)
    (registers : ∀ i : BitVec 5, i ≠ 10#5 → i ≠ 9#5 →
      tested.readReg64 (.gpr i) = state.readReg64 (.gpr i)) :
    ChunkGateState start tested consumed count encoded := by
  refine ⟨pc, status.trans before.running, sp.trans before.stack,
    (registers 19 (by decide) (by decide)).trans before.source, ?_,
    (registers 21 (by decide) (by decide)).trans before.scratch,
    (registers 22 (by decide) (by decide)).trans before.target, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg BitVec.toNat (registers 20 (by decide) (by decide))).trans before.count
  · rw [show tested.readReg64 .x23 = state.readReg64 .x23 from registers 23 (by decide) (by decide),
      ← before.position, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [← len, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [mem, blockCursorSlot, sp]
    exact before.cursor
  · exact mem.symm ▸ before.output
  · exact mem.symm ▸ before.memory
  · exact mem.symm ▸ before.saved
  · exact mem.symm ▸ before.stackRead

def ChunkRound (start : Invocation) (consumed written : Nat) (payload : List UInt8)
    (retired : Nat) (trace : List Access) : Prop :=
  ∃ before returned bytes count log,
    ChunkGrant start before consumed (min (start.place.input.size - consumed) 65536) written ∧
    CallResult (blockBase start.cpu.pc) before returned bytes count log ∧
    payload = bytes.toList ∧ retired = 6 + 7 + (count + 1) ∧
    trace = chunkSchedule start.cpu.pc (frameRegion start).base ++ Encoder.accesses log ++ fetches start.cpu.pc [208]

set_option maxHeartbeats 3500000 in
theorem replay_one_chunk {start : Invocation} (entry : Entry start) {state : State} {consumed : Nat}
    {encoded : List UInt8} (before : LoopState start state consumed encoded)
    (more : consumed < start.place.input.size) (inputFits : start.place.input.size < 2 ^ 32)
    (scratchFits : 32776 ≤ start.place.scratchCapacity)
    (outputFits : SnappyReference.byteListHeaderSize + SnappyReference.blockBound start.place.input.size ≤
      start.place.outputCapacity) :
    ∃ after bytes count trace, count ≤ chunkBound ∧ ActualPath start.cpu.pc count trace state after ∧
      EnvironmentPreserved state after ∧ LoopState start after (consumed + min (start.place.input.size - consumed) 65536) (encoded ++ bytes) ∧
        ChunkRound start consumed (bodyBytes start encoded).length bytes count trace := by
  let length := min (start.place.input.size - consumed) 65536
  have work := chunkCount_bound more
  have small : length ≤ 65536 := work.2.1
  have total : consumed + length ≤ start.place.input.size := work.2.2
  have posTest : ¬ (state.readReg64 .x20).toNat ≤ (state.readReg64 .x23).toNat := by
    rw [before.count, before.position]
    omega
  obtain ⟨tested, _, gate, pc, count, mem, stack, live, kept, gateTrace⟩ :=
    replay_chunk_gate (before.memory.wrapper_image entry) before.running before.pc
  simp only [posTest, ite_false] at gate pc count gateTrace
  rw [before.count, before.position] at count
  have readySpec := gate_fields before pc count mem stack live kept
  have cap := entry.chunk_room before more outputFits
  obtain ⟨call, _, args, ready, argsTrace⟩ := replay_chunk_args entry readySpec total small scratchFits cap
  let grant := ready.grant
  let block := grant.entry entry
  obtain ⟨ret, elements, retired, log, result⟩ := Snappy.CompressBlock.ARM64.compress_call_tight block
  let after := ret.setPC (start.cpu.pc + 156#64)
  have retPC : ret.pc = start.cpu.pc + 208#64 := result.runs.returnsToLink.trans grant.link
  have stable := result.runs.abi
  have retSP : ret.sp = (frameRegion start).base := (congrArg State.sp stable.stable).trans grant.stack
  have memory := grant.return_kept result
  have back := replay_backedge (memory.wrapper_image entry) result.running retPC
  have resultSize : elements.size ≤ length + length / 15 + 1 := by simpa only [grant.size] using result.tight
  have lengthEq : elements.toList.length = elements.size := by simp [EthLib.Base.toList_eq_data_toList]
  have bytesEq : bodyBytes start (encoded ++ elements.toList) = bodyBytes start encoded ++ elements.toList := by
    simp [bodyBytes, List.append_assoc]
  have merged : Chunks (inputPrefix start (consumed + length)) (encoded ++ elements.toList) := by
    have blockResult := result.reference
    rw [grant.input_slice entry] at blockResult
    rw [← inputPrefix_extend]
    exact before.reference.snoc blockResult
  have oldBudget := before.room more
  have finished : (bodyBytes start (encoded ++ elements.toList)).length ≤ SnappyReference.blockBound start.place.input.size := by
    rw [bytesEq, List.length_append, lengthEq]
    have permitted := next_chunk_room total oldBudget
    omega
  have continued : consumed + length < start.place.input.size →
      (bodyBytes start (encoded ++ elements.toList)).length ≤
        consumed + length + (consumed + length) / 15 + (consumed + length) / 65536 + 5 := by
    intro remains
    have full : length = 65536 := by dsimp [length] at *; omega
    have added := full_chunk_preserves_budget oldBudget (by simpa only [full] using resultSize)
    rwa [bytesEq, List.length_append, lengthEq, full]
  have retCursor : ret.mem.read64 (blockCursorSlot ret) =
      start.place.target.base + BitVec.ofNat 64 (24 + (bodyBytes start (encoded ++ elements.toList)).length) := by
    rw [blockCursorSlot, retSP, ← grant.stack, ← blockCursorSlot, ← grant.cursor, result.cursor, grant.output,
      BitVec.add_assoc, ← BitVec.ofNat_add, bytesEq, List.length_append, lengthEq, Nat.add_assoc]
  have kind : ∀ r : BitVec 5, 18 ≤ r.toNat → ret.readReg64 (.gpr r) = call.readReg64 (.gpr r) := by
    intro r retained
    have truth : ¬(r.toNat < 18 ∧ r ≠ 1 ∧ r ≠ 2) := by omega
    simp only [State.readReg64, RegFile.read, stable.registers r (decide_eq_false truth)]
  have completePath := ((wrapper_path gate).append (wrapper_path args)).append
    ((Encoder.path (base := start.cpu.pc) result.runs).append (wrapper_path back))
  refine ⟨after, elements.toList, _, _, ?_, completePath, (gate.environment.trans args.environment).trans
    ((encoder_environment result.runs).trans back.environment), ⟨rfl, result.running, retSP,
    (kind 19 (by decide)).trans ready.source, ?_, (kind 21 (by decide)).trans ready.scratch,
    (kind 22 (by decide)).trans ready.target, ?_, total, retCursor, ?_, merged, finished, continued, memory,
    grant.saved_untouched (after := ret) entry result ready.saved, grant.stack_stays_readable (after := ret) result ready.stackRead⟩, ?_⟩
  · have limit := result.bound
    rw [grant.size] at limit
    have upper := retirement_mono (n := min (start.place.input.size - consumed) 65536) small
    unfold chunkBound
    omega
  · exact (congrArg BitVec.toNat (kind 20 (by decide))).trans ready.countWord
  · change (ret.readReg64 .x23).toNat = _
    rw [show ret.readReg64 .x23 = call.readReg64 .x23 from kind 23 (by decide), ready.position, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rw [bytesEq]
    exact grant.output_extended (after := ret) entry result ready.output
  · refine ⟨call, ret, elements, retired, log, grant, result, rfl, rfl, ?_⟩
    rw [gateTrace, argsTrace]
    simp [chunkSchedule, fetches, fetchAt, instructionAccess, retPC]

end Snappy.Compress.ARM64
