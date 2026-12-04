import SnappyProofs.Compress.ARM64LoopStep

namespace Snappy.Compress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64 (StackSaved StackReadable)
open Snappy.CompressBlock.ARM64 (spanBytes)

structure LoopDone (start : Invocation) (s : State) (encoded : List UInt8) : Prop where
  pc : s.pc = start.cpu.pc + 212#64
  running : s.status = .Running
  stack : s.sp = (frameRegion start).base
  target : s.readReg64 .x22 = start.place.target.base
  cursor : s.mem.read64 (blockCursorSlot s) =
    start.place.target.base + BitVec.ofNat 64 (24 + (bodyBytes start encoded).length)
  payload : spanBytes s.mem (outputBody start) (bodyBytes start encoded).length = bodyBytes start encoded
  reference : Chunks start.place.input encoded
  size : (bodyBytes start encoded).length ≤ SnappyReference.blockBound start.place.input.size
  memory : MemoryKept start s.mem
  saved : StackSaved start.cpu s.mem
  stackRead : StackReadable s.mem (frameRegion start).base

theorem inputPrefix_all (s : Invocation) : inputPrefix s s.place.input.size = s.place.input := by
  have len : s.place.input.toList.length = s.place.input.size := by simp [EthLib.Base.toList_eq_data_toList]
  rw [inputPrefix, ← len, List.take_length]
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp [EthLib.Base.toList_eq_data_toList]

theorem loop_finished {start : Invocation} (entry : Entry start) {state : State} {encoded : List UInt8}
    (before : LoopState start state start.place.input.size encoded) :
    ∃ finish trace, ActualPath start.cpu.pc 2 trace state finish ∧ EnvironmentPreserved state finish ∧ LoopDone start finish encoded ∧ trace = fetches start.cpu.pc [156, 160] := by
  have complete : (state.readReg64 .x20).toNat ≤ (state.readReg64 .x23).toNat := by
    rw [before.count, before.position]
    exact Nat.le_refl _
  obtain ⟨finish, _, run, pc, _, mem, stack, live, registers, traceEq⟩ :=
    replay_chunk_gate (before.memory.wrapper_image entry) before.running before.pc
  simp only [complete, ite_true] at run pc traceEq
  refine ⟨finish, _, wrapper_path run, run.environment, ⟨pc, live.trans before.running, stack.trans before.stack,
    (registers 22 (by decide) (by decide)).trans before.target, ?_, mem.symm ▸ before.output,
    inputPrefix_all start ▸ before.reference, before.used, mem.symm ▸ before.memory, mem.symm ▸ before.saved,
    mem.symm ▸ before.stackRead⟩, traceEq⟩
  rw [blockCursorSlot, stack, mem]
  exact before.cursor

set_option maxHeartbeats 3500000 in
theorem replay_all_chunks {start : Invocation} (entry : Entry start) {state : State} {consumed : Nat}
    {encoded : List UInt8} (before : LoopState start state consumed encoded)
    (inputFits : start.place.input.size < 2 ^ 32) (scratchFits : 32776 ≤ start.place.scratchCapacity)
    (outputFits : SnappyReference.byteListHeaderSize + SnappyReference.blockBound start.place.input.size ≤
      start.place.outputCapacity) :
    ∃ finish serialized count trace,
      count ≤ chunkBound * (start.place.input.size - consumed) + 2 ∧
      ActualPath start.cpu.pc count trace state finish ∧ EnvironmentPreserved state finish ∧ LoopDone start finish serialized := by
  generalize remainingEq : start.place.input.size - consumed = remaining
  induction remaining using Nat.strongRecOn generalizing state consumed encoded with
  | ind remaining ih =>
    by_cases more : consumed < start.place.input.size
    · let length := min (start.place.input.size - consumed) 65536
      have positive : 0 < length := (chunkCount_bound more).1
      have fits : consumed + length ≤ start.place.input.size := (chunkCount_bound more).2.2
      obtain ⟨middle, bytes, first, _, bounded, run, effects, next, _⟩ :=
        replay_one_chunk entry before more inputFits scratchFits outputFits
      obtain ⟨finish, serialized, rest, _, suffixBound, suffix, suffixEffects, final⟩ := ih
        (start.place.input.size - (consumed + length)) (by omega) next rfl
      refine ⟨finish, serialized, _, _, ?_, run.append suffix, effects.trans suffixEffects, final⟩
      have smaller : (start.place.input.size - (consumed + length)) + 1 ≤ remaining := by omega
      have compared := Nat.mul_le_mul_left chunkBound smaller
      rw [Nat.mul_add, Nat.mul_one] at compared
      omega
    · have same : consumed = start.place.input.size := by have := before.within; omega
      subst consumed
      obtain ⟨finish, _, run, effects, result, _⟩ := loop_finished entry before
      exact ⟨finish, encoded, 2, _, by omega, run, effects, result⟩

end Snappy.Compress.ARM64
