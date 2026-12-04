import SnappyProofs.FrameCompress.ARM64Iteration

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64 (StackReadable StackSaved)

private theorem bound_min (size : Nat) : 10 ≤ SnappyReference.frameBound size := by
  unfold SnappyReference.frameBound
  rw [show EthLib.Networking.Snappy.streamIdentifier.length = 10 from rfl]
  omega

private theorem input_list_size (bytes : ByteArray) : bytes.toList.length = bytes.size := by
  rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]

structure LoopResult (s : Invocation) (initial finish : State) (position dst : Nat)
    (framed : List UInt8) (chunks : Nat) : Prop where
  reference : Snappy.FrameCompress.EncodedChunks (s.place.input.toList.drop position) framed chunks
  pc : finish.pc = s.place.code + 424#64
  stack : finish.sp = stackFloor s.cpu
  saved : StackSaved s.cpu finish.mem
  readable : StackReadable finish.mem finish.sp
  running : finish.status = .Running
  target : finish.readReg64 .x22 = s.place.target.base
  output : finish.readReg64 .x24 = targetOffset s.place (dst + framed.length)
  capacity : dst + framed.length ≤ s.place.outputCapacity
  immutable : Protected s finish.mem
  bytes : ∀ i, (within : i < framed.length) →
    finish.mem.read8 (targetOffset s.place (dst + i)) = (framed[i]'within).toBitVec
  outside : ∀ i < s.place.target.size, (i < dst ∨ dst + framed.length ≤ i) →
    finish.mem.cells (targetOffset s.place i) = initial.mem.cells (targetOffset s.place i)

inductive LoopObservation (s : Invocation) : Nat → Nat → List UInt8 →
    List Snappy.UncompressBlock.ARM64.Access → Prop where
  | done (position dst : Nat) (full : s.place.input.size ≤ position) :
      LoopObservation s position dst [] (Schedule.chunkGate s.place.code true)
  | next {position dst : Nat} {block tail : List UInt8} {headEvents suffix : List Snappy.UncompressBlock.ARM64.Access}
      (more : position < s.place.input.size)
      (first : IterationObservation s position dst block headEvents)
      (rest : LoopObservation s (position + nextWidth s position)
        (dst + (Snappy.FrameCompress.selectedChunk
          (chunkBytes s.place.input position (nextWidth s position)).toList block).length) tail suffix) :
      LoopObservation s position dst
        (Snappy.FrameCompress.selectedChunk
          (chunkBytes s.place.input position (nextWidth s position)).toList block ++ tail)
        (headEvents ++ suffix)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem replay_loop_observed {s : Invocation} (entry : Entry s) (images : CalleeImages s.place s.cpu.mem)
    (remaining : Nat) {cpu : State} {position dst : Nat} (initial : LoopReady s cpu position dst)
    (length : s.place.input.size - position = remaining) :
    ∃ finish steps trace framed chunks, MachinePath s.place.code steps trace cpu finish ∧
      steps ≤ iterationBound * remaining + 2 ∧ LoopResult s cpu finish position dst framed chunks ∧
      LoopObservation s position dst framed trace := by
  induction remaining using Nat.strongRecOn generalizing cpu position dst with
  | ind remaining ih =>
    have consumed := initial.processed
    by_cases noChunk : remaining = 0
    · have all : position = s.place.input.size := by omega
      have endInput : ¬position < s.place.input.size := by omega
      obtain ⟨finish, path, pc, mem, live, stack, target, out⟩ := initial.case_done_observed entry endInput
      have source : s.place.input.toList.drop position = [] := by
        rw [List.drop_eq_nil_iff, input_list_size]
        omega
      have capacity : dst ≤ s.place.outputCapacity := by
        have budget := initial.room
        rw [length, noChunk] at budget
        have lower := bound_min 0
        omega
      refine ⟨finish, 2, _, [], 0, .wrapper path, by omega, ⟨?_, pc, stack.trans initial.sp, mem ▸ initial.saved,
        ?_, live.trans initial.running, target.trans initial.target, ?_, by simpa using capacity,
        mem ▸ initial.immutable, by simp, ?_⟩, .done _ _ (by omega)⟩
      · rw [source]
        exact .empty
      · rw [mem, stack]
        exact initial.stack
      · simpa only [List.length_nil, Nat.add_zero] using out.trans initial.output
      · intro i _ _
        rw [mem]
    · have more : position < s.place.input.size := by omega
      let width := nextWidth s position
      let data := chunkBytes s.place.input position width
      have ⟨positive, _, fits⟩ := next_chunk more
      have advance : s.place.input.size - (position + width) = remaining - width := by omega
      have widthPositive : 0 < width := positive
      have decrease : remaining - width < remaining := by omega
      obtain ⟨next, _, _, block, one, bound, item, firstEvents⟩ := replay_iteration_observed entry images initial more
      let head := Snappy.FrameCompress.selectedChunk data.toList block
      obtain ⟨finish, _, _, tail, count, rest, cost, final, restEvents⟩ :=
        ih (remaining - width) decrease item.next advance
      have budget : iterationBound + (iterationBound * (remaining - width) + 2) ≤
          iterationBound * remaining + 2 := by
        have used := Nat.mul_le_mul_left iterationBound (show 1 + (remaining - width) ≤ remaining by omega)
        rw [Nat.mul_add, Nat.mul_one] at used
        omega
      have split : s.place.input.toList.drop position =
          data.toList ++ s.place.input.toList.drop (position + width) := by
        have view : data.toList = (s.place.input.toList.drop position).take width := by
          rw [show data = ((s.place.input.toList.drop position).take width).toByteArray from rfl,
            EthLib.Base.toList_eq_data_toList, List.toList_data_toByteArray]
        rw [view, ← List.drop_drop]
        exact (List.take_append_drop width _).symm
      have size : data.toList.length = width := by
        rw [input_list_size]
        exact chunkBytes_size fits
      have maximal : data.toList.length = min (s.place.input.toList.drop position).length
          EthLib.Networking.Snappy.maxChunkLength := by
        rw [size, List.length_drop, input_list_size]
        rfl
      have reference := Snappy.FrameCompress.EncodedChunks.chunk split
        (by rw [size]; exact positive) maximal item.encoding final.reference
      have output : finish.readReg64 .x24 = targetOffset s.place (dst + (head ++ tail).length) := by
        rw [final.output, List.length_append, Nat.add_assoc]
      have capacity : dst + (head ++ tail).length ≤ s.place.outputCapacity := by
        rw [List.length_append, ← Nat.add_assoc]
        exact final.capacity
      refine ⟨finish, _, _, head ++ tail, count + 1, one.append rest, by omega,
        ⟨reference, final.pc, final.stack, final.saved, final.readable, final.running, final.target,
          output, capacity, final.immutable, ?_, ?_⟩, .next more firstEvents restEvents⟩
      · intro i within
        by_cases first : i < head.length
        · rw [List.getElem_append_left first]
          have location : dst + i < s.place.target.size := by
            rw [List.length_append] at capacity
            have := entry.capacityFits
            omega
          have remains : finish.mem.cells (targetOffset s.place (dst + i)) =
              next.mem.cells (targetOffset s.place (dst + i)) :=
            final.outside (dst + i) location (Or.inl (by change dst + i < dst + head.length; omega))
          rw [Memory.read8, remains]
          exact item.bytes i first
        · let j := i - head.length
          have tailFits : j < tail.length := by
            rw [List.length_append] at within
            dsimp [j]
            omega
          have index : dst + head.length + j = dst + i := by dsimp [j]; omega
          rw [List.getElem_append_right (Nat.le_of_not_gt first), ← index]
          exact final.bytes j tailFits
      · intro i inside outside
        have beforeTail : i < dst + head.length ∨ dst + head.length + tail.length ≤ i := by
          rw [List.length_append] at outside
          omega
        have beforeHead : i < dst ∨ dst + head.length ≤ i := by
          rw [List.length_append] at outside
          omega
        exact (final.outside i inside beforeTail).trans (item.unaffected i inside beforeHead)

theorem replay_loop {s : Invocation} (entry : Entry s) (images : CalleeImages s.place s.cpu.mem)
    (remaining : Nat) {cpu : State} {position dst : Nat} (initial : LoopReady s cpu position dst)
    (length : s.place.input.size - position = remaining) :
    ∃ finish steps trace framed chunks, MachinePath s.place.code steps trace cpu finish ∧
      steps ≤ iterationBound * remaining + 2 ∧ LoopResult s cpu finish position dst framed chunks := by
  obtain ⟨finish, steps, trace, framed, chunks, path, limit, fields, _⟩ :=
    replay_loop_observed entry images remaining initial length
  exact ⟨finish, steps, trace, framed, chunks, path, limit, fields⟩

end Snappy.FrameCompress.ARM64
