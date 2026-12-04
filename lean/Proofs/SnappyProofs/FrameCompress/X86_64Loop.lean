import SnappyProofs.FrameCompress.X86_64EncodePhase
import SnappyProofs.FrameCompress.X86_64ChunkGate
import SnappyProofs.FrameCompress.X86_64RoundSchedule

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.CompressBlock.X86_64 (ContainsByte Extent WriteSpan)
open Snappy.FrameCompress (EncodedChunks BlockEncoding selectedChunk)

def remaining (s : Invocation) (position : Nat) : Nat := s.place.input.size - position

def nextWidth (s : Invocation) (position : Nat) : Nat := min (remaining s position) 65536

def targetAt (s : Invocation) (cursor : Nat) : Val := s.place.target + BitVec.ofNat 64 cursor

def workRegion (s : Invocation) (address : Val) : Prop :=
  s.place.workspace.contains address ∨ (slice s.place.stack 0 104).contains address

/-- Read-only mappings and the saved caller bank stay stable between chunks.
ByteList output is tracked independently as an adjacent sequence of writes. -/
structure LoopReady (s : Invocation) (cpu : Cpu) (position cursor : Nat) : Prop where
  pc : cpu.rip = s.place.code + 116#64
  live : cpu.ms = none
  stack : cpu.regs.rsp = s.place.localBase
  source : cpu.regs.rbx = s.place.source
  count : cpu.regs.r12.toNat = s.place.input.size
  offset : cpu.regs.r15.toNat = position
  output : cpu.regs.r14 = s.place.target
  pointer : cpu.regs.rbp = targetAt s cursor
  scratch : cpu.regs.r13 = s.place.scratch
  wrapper : ImageLoaded s.place.code cpu.mem
  crc : Snappy.Crc32c.X86_64.ImageLoaded (crcBase s.place.code) cpu.mem
  encoder : Snappy.CompressBlock.X86_64.ImageLoaded (blockBase s.place.code) cpu.mem
  sourceBytes : ∀ i b, s.place.input.toList[i]? = some b →
    cpu.mem.read (s.place.source + BitVec.ofNat 64 i) = b.toBitVec
  scratchRoom : 109272 ≤ s.place.scratchCapacity
  processed : position ≤ s.place.input.size
  room : cursor + SnappyReference.frameBound (remaining s position) - 10 ≤ s.place.outputCapacity

def itemBytes (s : Invocation) (position : Nat) (block : List UInt8) : List UInt8 :=
  selectedChunk (chunkBytes s position (nextWidth s position)).toList block

def maxPerChunk : Nat := 192 + 32 * 65536 + Snappy.CompressBlock.X86_64.callRetirementBound 65536

inductive LoopSchedule (s : Invocation) : Nat → Nat → List UInt8 → List (List Access) → Prop where
  | done (position cursor : Nat) (finish : s.place.input.size ≤ position) :
      LoopSchedule s position cursor [] (chunkCheckTrace s.place.code)
  | more {position cursor : Nat} {block tail : List UInt8} {before after : List (List Access)}
      {events : List Observation}
      (continues : position < s.place.input.size)
      (frame : RoundSchedule s position cursor (nextWidth s position) block events)
      (observed : before = events.map Observation.accesses)
      (rest : LoopSchedule s (position + nextWidth s position) (cursor + (itemBytes s position block).length)
        tail after) :
      LoopSchedule s position cursor (itemBytes s position block ++ tail) (before ++ after)

structure IterationDone (s : Invocation) (start finish : Cpu) (position cursor : Nat)
    (block : List UInt8) (trace : List Observation) : Prop where
  next : LoopReady s finish (position + nextWidth s position) (cursor + (itemBytes s position block).length)
  encoding : BlockEncoding (chunkBytes s position (nextWidth s position)).toList block
  cost : trace.length ≤ maxPerChunk
  contents : ∀ i (bound : i < (itemBytes s position block).length),
    finish.mem.read (targetAt s cursor + BitVec.ofNat 64 i) = ((itemBytes s position block)[i]).toBitVec
  unchanged : ∀ a, ¬workRegion s a →
    ¬ContainsByte (targetAt s cursor) (itemBytes s position block).length a → finish.mem.read a = start.mem.read a
  schedule : RoundSchedule s position cursor (nextWidth s position) block trace

structure LoopDone (s : Invocation) (start finish : Cpu) (position cursor : Nat)
    (framed : List UInt8) (chunks : Nat) (trace : List Observation) : Prop where
  result : EncodedChunks (s.place.input.toList.drop position) framed chunks
  cost : trace.length ≤ maxPerChunk * remaining s position + 2
  pc : finish.rip = s.place.code + 432#64
  live : finish.ms = none
  stack : finish.regs.rsp = s.place.localBase
  output : finish.regs.r14 = s.place.target
  pointer : finish.regs.rbp = targetAt s (cursor + framed.length)
  wrapper : ImageLoaded s.place.code finish.mem
  capacity : cursor + framed.length ≤ s.place.outputCapacity
  contents : ∀ i (bound : i < framed.length),
    finish.mem.read (targetAt s cursor + BitVec.ofNat 64 i) = (framed[i]).toBitVec
  unchanged : ∀ a, ¬workRegion s a → ¬ContainsByte (targetAt s cursor) framed.length a →
    finish.mem.read a = start.mem.read a
  schedule : LoopSchedule s position cursor framed (trace.map Observation.accesses)

theorem nextWidth_pos {s : Invocation} {position : Nat} (more : position < s.place.input.size) :
    0 < nextWidth s position := by unfold nextWidth remaining; omega

theorem nextWidth_fits {s : Invocation} {position : Nat} (inside : position ≤ s.place.input.size) :
    position + nextWidth s position ≤ s.place.input.size := by unfold nextWidth remaining; omega

theorem input_list_size (bytes : ByteArray) : bytes.toList.length = bytes.size := by
  rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]

private theorem splitChunk (s : Invocation) (position : Nat) :
    s.place.input.toList.drop position =
      (chunkBytes s position (nextWidth s position)).toList ++
        s.place.input.toList.drop (position + nextWidth s position) := by
  rw [chunkBytes, EthLib.Base.toList_eq_data_toList
    (((s.place.input.toList.drop position).take (nextWidth s position)).toByteArray),
    List.toList_data_toByteArray, ← List.drop_drop]
  exact (List.take_append_drop ..).symm

theorem target_add (s : Invocation) (i j : Nat) :
    targetAt s i + BitVec.ofNat 64 j = targetAt s (i + j) := by
  simp only [targetAt, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem target_indices {s : Invocation} {i j : Nat}
    (a : i ≤ s.place.outputCapacity) (b : j ≤ s.place.outputCapacity)
    (layout : Entry s) (same : targetAt s i = targetAt s j) : i = j := by
  have physical := layout.mapped s.place.output (by simp)
  change s.place.target.toNat + max s.place.outputCapacity 8 ≤ 2 ^ 47 at physical
  have eq := congrArg BitVec.toNat ((BitVec.add_right_inj s.place.target).mp same)
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using eq

private theorem finish_loop {s : Invocation} {cpu : Cpu} {position cursor : Nat}
    (entry : Entry s) (start : LoopReady s cpu position cursor)
    (noMore : s.place.input.size ≤ position) :
    ∃ finish trace, LinkedPath s.place.code cpu finish trace ∧ LoopDone s cpu finish position cursor [] 0 trace := by
  have target : canonical (s.place.code + 432#64) = true :=
    entry.code_target (region := s.place.wrapper) (by simp [Placement.codeRegions]) (i := 432) (by change _ < 478; decide)
  obtain ⟨finish, path, pc, life, memory, regs⟩ := replay_chunk_check start.wrapper start.pc start.live target
  obtain ⟨trace, linked, accesses⟩ := path.linked
  have count := congrArg List.length accesses
  simp [chunkCheckTrace] at count
  have empty : s.place.input.toList.drop position = [] := List.drop_eq_nil_iff.mpr (by
    rw [input_list_size]
    exact noMore)
  have needed := start.room
  have left : remaining s position = 0 := by unfold remaining; omega
  rw [left] at needed
  have boundZero : SnappyReference.frameBound 0 = 10 := by decide
  rw [boundZero] at needed
  refine ⟨finish, trace, linked, ⟨empty.symm ▸ EncodedChunks.empty, by omega, ?_, life, ?_, ?_, ?_,
    memory.symm ▸ start.wrapper, by simp; omega, by simp, fun a _ _ => congrArg (fun m => Mem.read m a) memory, ?_⟩⟩
  · simpa only [start.count, start.offset, noMore, ite_true] using pc
  · rw [regs, start.stack]
  · rw [regs, start.output]
  · simpa [regs] using start.pointer
  · rw [accesses]
    exact .done _ _ noMore

set_option maxHeartbeats 12000000 in
theorem replay_loop {s : Invocation} (entry : Entry s)
    (round : ∀ {cpu position cursor}, LoopReady s cpu position cursor → position < s.place.input.size →
      ∃ finish block events, LinkedPath s.place.code cpu finish events ∧ IterationDone s cpu finish position cursor block events)
    {cpu position cursor} (state : LoopReady s cpu position cursor) :
    ∃ finish trace framed chunks, LinkedPath s.place.code cpu finish trace ∧
      LoopDone s cpu finish position cursor framed chunks trace := by
  generalize left : remaining s position = fuel
  induction fuel using Nat.strongRecOn generalizing cpu position cursor with
  | ind fuel ih =>
    by_cases more : position < s.place.input.size
    · obtain ⟨middle, block, first, execution, item⟩ := round state more
      let head := itemBytes s position block
      let width := nextWidth s position
      have widthPos : 0 < width := nextWidth_pos more
      have widthFits : position + width ≤ s.place.input.size := nextWidth_fits state.processed
      have decr : remaining s (position + width) < fuel := by unfold remaining at *; omega
      obtain ⟨finish, after, tail, chunks, continuation, rest⟩ :=
        ih (remaining s (position + width)) decr item.next rfl
      have dataSize : (chunkBytes s position width).toList.length = width := by
        rw [input_list_size, chunk_size widthFits]
      have sourceLength : (s.place.input.toList.drop position).length = remaining s position := by
        rw [List.length_drop, input_list_size]
        rfl
      have reference : EncodedChunks (s.place.input.toList.drop position) (head ++ tail) (chunks + 1) := by
        apply EncodedChunks.chunk (splitChunk s position) (by rw [dataSize]; exact widthPos)
          (by rw [dataSize, sourceLength]; rfl) item.encoding rest.result
      have capacity : cursor + (head ++ tail).length ≤ s.place.outputCapacity := by
        simp only [List.length_append]
        simpa only [Nat.add_assoc] using rest.capacity
      have count : (first ++ after).length ≤ maxPerChunk * remaining s position + 2 := by
        rw [List.length_append, left]
        have added := Nat.mul_le_mul_left maxPerChunk (show 1 + remaining s (position + width) ≤ fuel by omega)
        rw [Nat.mul_add, Nat.mul_one] at added
        exact Nat.le_trans (Nat.add_le_add item.cost rest.cost)
          (by simpa only [Nat.add_assoc] using Nat.add_le_add_right added 2)
      refine ⟨finish, first ++ after, head ++ tail, chunks + 1, execution.append continuation,
        ⟨reference, count, rest.pc, rest.live, rest.stack, rest.output, ?_, rest.wrapper, capacity, ?_, ?_, ?_⟩⟩
      · simpa only [List.length_append, Nat.add_assoc] using rest.pointer
      · intro i hi
        by_cases first : i < head.length
        · have index : cursor + i ≤ s.place.outputCapacity := by simp only [List.length_append] at capacity; omega
          have preserved : ¬ContainsByte (targetAt s (cursor + head.length)) tail.length
              (targetAt s cursor + BitVec.ofNat 64 i) := by
            rintro ⟨j, hj, eq⟩
            rw [target_add, target_add] at eq
            have idx : cursor + head.length + j ≤ s.place.outputCapacity := by
              simp only [List.length_append] at capacity
              omega
            have same := target_indices index idx entry eq
            omega
          have output : s.place.output.contains (targetAt s cursor + BitVec.ofNat 64 i) := by
            rw [target_add]
            exact ⟨cursor + i, by change _ < max s.place.outputCapacity 8; simp only [List.length_append] at capacity; omega, rfl⟩
          have outside : ¬workRegion s (targetAt s cursor + BitVec.ofNat 64 i) := by
            intro hit
            rcases hit with workspace | stack
            · exact entry.separatedScratch s.place.output (by simp) _ workspace output
            · exact entry.separatedStack s.place.output (by simp) _
                (slice_contains (by change 0 + 104 ≤ 152; decide) stack) output
          rw [rest.unchanged _ outside preserved, List.getElem_append_left first]
          exact item.contents i first
        · have limit : head.length ≤ i := by omega
          let j := i - head.length
          have beyond : j < tail.length := by simp only [List.length_append] at hi; dsimp [j]; omega
          have offset : targetAt s cursor + BitVec.ofNat 64 i =
              targetAt s (cursor + head.length) + BitVec.ofNat 64 j := by
            rw [target_add, target_add, Nat.add_assoc, Nat.add_sub_cancel' limit]
          rw [offset, List.getElem_append_right limit]
          exact rest.contents j beyond
      · intro a unowned outside
        have notHead : ¬ContainsByte (targetAt s cursor) head.length a := by
          rintro ⟨i, hi, eq⟩
          exact outside ⟨i, by simp only [List.length_append]; omega, eq⟩
        have notTail : ¬ContainsByte (targetAt s (cursor + head.length)) tail.length a := by
          rintro ⟨i, hi, eq⟩
          rw [target_add, Nat.add_assoc, ← target_add s cursor] at eq
          exact outside ⟨head.length + i, by simp only [List.length_append]; omega, eq⟩
        exact (rest.unchanged _ unowned notTail).trans (item.unchanged _ unowned notHead)
      · rw [List.map_append]
        exact .more more item.schedule rfl rest.schedule
    · obtain ⟨finish, trace, path, final⟩ := finish_loop entry state (by omega)
      exact ⟨finish, trace, [], 0, path, final⟩

end Snappy.FrameCompress.X86_64
