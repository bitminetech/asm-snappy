import SnappyProofs.FrameCompress.ARM64Finish

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.GetUncompressedLength.ARM64 (stackRegisters)
open EthLib.Networking.Snappy (streamIdentifier)

structure InvocationResult (s : Invocation) (finish : State) : Prop where
  ret : finish.pc = s.cpu.readReg64 .lr
  sp : finish.sp = s.cpu.sp
  live : finish.status = .Running
  saved : ∀ i : Fin stackRegisters.length, finish.readReg64 stackRegisters[i] = s.cpu.readReg64 stackRegisters[i]
  immutable : Protected s finish.mem
  result : (rejected s.place ∧ finish.readReg64 .x0 = 1 ∧ finish.mem = (Snappy.GetUncompressedLength.ARM64.prelude s.cpu).mem) ∨
    (¬rejected s.place ∧ finish.readReg64 .x0 = 0 ∧ ∃ stream : List UInt8,
      SnappyReference.frameEncoding s.place.input stream.toByteArray ∧
      finish.mem.read64 (targetOffset s.place 8) = 24#64 ∧
      finish.mem.read64 (targetOffset s.place 16) = BitVec.ofNat 64 stream.length ∧
      ∀ i, (within : i < stream.length) → finish.mem.read8 (targetOffset s.place (24 + i)) = (stream[i]'within).toBitVec)

def invocationBound (s : Invocation) : Nat := 53 + iterationBound * s.place.input.size

structure Published (s : Invocation) (finish : State) (stream : List UInt8) : Prop where
  status : finish.readReg64 .x0 = 0
  extent : stream.length ≤ SnappyReference.frameBound s.place.input.size
  count : finish.mem.read64 (targetOffset s.place 16) = BitVec.ofNat 64 stream.length
  bytes : ∀ i, (within : i < stream.length) →
    finish.mem.read8 (targetOffset s.place (24 + i)) = (stream[i]'within).toBitVec

def Schedule.refusal (s : Invocation) : List Snappy.UncompressBlock.ARM64.Access :=
  Schedule.prefix s ++ [fetch s.place.code 448] ++ epilogue s.place.code (stackFloor s.cpu)

def Schedule.success (s : Invocation) (body : List Snappy.UncompressBlock.ARM64.Access) :
    List Snappy.UncompressBlock.ARM64.Access :=
  (Schedule.prefix s ++ identifier s.place.code (s.place.target.base + 24#64)) ++ body ++
    (publish s.place.code s.place.target.base ++ epilogue s.place.code (stackFloor s.cpu))

inductive InvocationObservation (s : Invocation) (finish : State) :
    List Snappy.UncompressBlock.ARM64.Access → Prop where
  | refused (small : rejected s.place) (status : finish.readReg64 .x0 = 1) :
      InvocationObservation s finish (Schedule.refusal s)
  | succeeded {framed : List UInt8} {events : List Snappy.UncompressBlock.ARM64.Access}
      (enough : ¬rejected s.place) (body : LoopObservation s 0 34 framed events)
      (published : Published s finish (streamIdentifier ++ framed)) :
      InvocationObservation s finish (Schedule.success s events)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem replay_frame_compress_observed (s : Invocation) (entry : Entry s) (images : CalleeImages s.place s.cpu.mem) :
    ∃ finish spent trace, MachinePath s.place.code spent trace s.cpu finish ∧
      spent ≤ invocationBound s ∧ InvocationResult s finish ∧ InvocationObservation s finish trace := by
  by_cases checked : rejected s.place
  · obtain ⟨finish, steps, path, bound, refused⟩ := replay_refusal_observed entry checked
    refine ⟨finish, steps, _, .wrapper path, ?_,
      ⟨refused.returnAddress, refused.sp, refused.live, refused.preserved, refused.mem ▸ entry.prologue_protected,
        .inl ⟨checked, refused.status, refused.mem⟩⟩, .refused checked refused.status⟩
    unfold invocationBound
    omega
  · obtain ⟨start, startTicks, setup, overhead, ready, memory⟩ := start_loop_observed entry checked
    obtain ⟨body, bodyTicks, _, framed, count, loop, cost, done, bodyEvents⟩ :=
      replay_loop_observed entry images s.place.input.size ready (Nat.sub_zero _)
    obtain ⟨finish, returned, completed⟩ := finish_body_observed entry done
    let stream := streamIdentifier ++ framed
    have encoding : SnappyReference.frameEncoding s.place.input stream.toByteArray := by
      have raw := done.reference
      rw [List.drop_zero] at raw
      have data : s.place.input.toList.toByteArray = s.place.input := by
        apply ByteArray.ext
        apply Array.toList_inj.mp
        rw [List.toList_data_toByteArray, EthLib.Base.toList_eq_data_toList]
      simpa only [stream, data] using raw.frame_encoding
    have word : finish.mem.read64 (targetOffset s.place 16) = BitVec.ofNat 64 stream.length := by
      rw [completed.memory, write64_read64_same]
      simp [stream, show streamIdentifier.length = 10 from rfl]
    have ptr : finish.mem.read64 (targetOffset s.place 8) = 24#64 := by
      rw [completed.memory, write64_read64_outside, write64_read64_same]
      intro i room j place same
      unfold targetOffset at same
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at same
      have value := congrArg BitVec.toNat ((BitVec.add_right_inj s.place.target.base).mp same)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at value
      omega
    have output : ∀ i, (within : i < stream.length) →
        finish.mem.read8 (targetOffset s.place (24 + i)) = (stream[i]'within).toBitVec := by
      intro i within
      change _ = ((streamIdentifier ++ framed)[i]'within).toBitVec
      by_cases introByte : i < 10
      · have old := identifier_byte s ⟨i, introByte⟩
        have fits : 24 + i < s.place.target.size := by have := done.capacity; have := entry.capacityFits; omega
        have cell : finish.mem.cells (targetOffset s.place (24 + i)) = (identifierMemory s).cells (targetOffset s.place (24 + i)) := by
          rw [completed.targetOutside (24 + i) fits (.inr (by omega)),
            done.outside (24 + i) fits (.inl (by omega)), memory]
        rw [Memory.read8, cell]
        have atID : i < streamIdentifier.length := introByte
        rw [List.getElem_append_left atID]
        have addr : s.place.target.base + 24#64 + BitVec.ofNat 64 i = targetOffset s.place (24 + i) := by
          rw [targetOffset, BitVec.ofNat_add, BitVec.add_assoc]
        rw [addr] at old
        exact old
      · have atBody : streamIdentifier.length ≤ i := by change 10 ≤ i; omega
        let j := i - 10
        have valid : j < framed.length := by
          change i < (streamIdentifier ++ framed).length at within
          rw [List.length_append, show streamIdentifier.length = 10 from rfl] at within
          dsimp [j]
          omega
        have index : 34 + j = 24 + i := by dsimp [j]; omega
        rw [List.getElem_append_right atBody, ← index]
        exact completed.stream j valid
    refine ⟨finish, _, _, ((MachinePath.wrapper setup).append loop).append (.wrapper returned), ?_,
      ⟨completed.pc, completed.sp, completed.live, completed.preserved, completed.protectedMemory,
        .inr ⟨checked, completed.returnCode, stream, encoding, ptr, word, output⟩⟩, ?_⟩
    · unfold invocationBound
      omega
    · have length := encoding.1
      rw [List.size_toByteArray] at length
      exact .succeeded checked bodyEvents ⟨completed.returnCode, length, word, output⟩

theorem replay_frame_compress (s : Invocation) (entry : Entry s) (images : CalleeImages s.place s.cpu.mem) :
    ∃ finish spent trace, MachinePath s.place.code spent trace s.cpu finish ∧
      spent ≤ invocationBound s ∧ InvocationResult s finish := by
  obtain ⟨finish, steps, trace, path, limit, fields, _⟩ := replay_frame_compress_observed s entry images
  exact ⟨finish, steps, trace, path, limit, fields⟩

end Snappy.FrameCompress.ARM64
