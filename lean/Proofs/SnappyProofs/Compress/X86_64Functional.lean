import SnappyProofs.Compress.X86_64Loop
import SnappyProofs.Compress.X86_64TailScope
import SnappyProofs.Compress.X86_64Runtime
import SnappyProofs.Compress.X86_64TraceCount

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access DataTrace ReadHistory KnownAfter WrittenBytes world
  callRetirementBound bodyRetirementBound)
open EthLib.Networking.Snappy

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

inductive TraceLayout (s : Invocation) (finish : Cpu) : List Access → Prop where
  | large (refusal : refused s.place = some .tooLarge) :
      TraceLayout s finish (guardedTrace s.place ++ largeTail s.place)
  | short (refusal : refused s.place = some .bufferTooSmall) :
      TraceLayout s finish (guardedTrace s.place ++ shortTail s.place)
  | success {start terminal : Cpu} {elements : List UInt8} {n : Nat} {repeated : List Access}
      (ready : refused s.place = none)
      (loop : LoopReplay s start 0 [] terminal elements n repeated)
      (result : outputBytes {s with cpu := finish} = producedBytes s.place elements)
      (count : outputCount {s with cpu := finish} = (producedBytes s.place elements).length) :
      TraceLayout s finish (guardedTrace s.place ++ initTrace s.place ++ repeated ++ successTail s.place)

structure Complete (s : Invocation) (finish : Cpu) (n : Nat) (trace : List Access) : Prop where
  path : Path s.place.code s.cpu finish n trace
  bound : n ≤ instructionBound s
  reference : Reference s {s with cpu := finish}
  footprint : Footprint s {s with cpu := finish} trace
  abi : ABI s {s with cpu := finish}
  layout : TraceLayout s finish trace

theorem instruction_bound {s : Invocation} {n : Nat}
    (steps : n ≤ 128 + remainingCalls s.place 0 * maxChunkSteps) : n ≤ instructionBound s := by
  have callCount : remainingCalls s.place 0 ≤ s.place.input.size / 65536 + 1 := by
    unfold remainingCalls
    omega
  have allowance : maxChunkSteps ≤ 54 + bodyRetirementBound 65536 := by
    unfold maxChunkSteps callRetirementBound
    omega
  exact Nat.le_trans steps (Nat.add_le_add_left (Nat.mul_le_mul callCount allowance) _)

theorem refusal_reference {s : Invocation} (entry : Entry s) {finish : Cpu} {reason : SnappyReference.Refusal}
    (refusal : refused s.place = some reason) (status : finish.regs.rax = BitVec.ofNat 64 reason.status)
    (memory : finish.mem = savedMemory s) : Reference s {s with cpu := finish} := by
  unfold Reference
  rw [refusal]
  refine ⟨?_, status, ?_⟩
  · rw [memory]
    exact saved_words entry (entry.separatedStack s.place.output (by simp))
      (fun i width => ⟨i, Nat.lt_of_lt_of_le width (Nat.le_max_right _ _), rfl⟩)
  · intro a area
    rw [memory]
    exact saved_outside entry (fun stack => entry.separatedStack s.place.output (by simp) _ stack area)

theorem refusal_footprint {s : Invocation} (entry : Entry s) {finish : Cpu} {n : Nat} {tail : List Access}
    (ran : Path s.place.code s.cpu finish n (guardedTrace s.place ++ tail))
    (scope : DataTrace (SavedRead s) (Writable s) tail) (memory : finish.mem = savedMemory s) :
    Footprint s {s with cpu := finish} (guardedTrace s.place ++ tail) := by
  apply footprint_from_scope ran
  · exact (guarded_scope.weaken (fun _ h => .inl h) (fun _ h => h)).append
      (scope.weaken (fun _ h => restore_readable h) (fun _ h => h))
  · exact (ReadHistory.from_bounds guarded_scope (fun _ h => h)).append (refused_history scope)
  · intro addr outside
    rw [memory]
    exact saved_outside entry (fun h => outside (.inl h))

theorem successful_footprint {s : Invocation} {finish : Cpu} {steps : Nat} {initial terminal : Cpu}
    {elements : List UInt8} {loopSteps : Nat} {loopTrace : List Access}
    (run : Path s.place.code s.cpu finish steps
      (guardedTrace s.place ++ initTrace s.place ++ loopTrace ++ successTail s.place))
    (loop : LoopReplay s initial 0 [] terminal elements loopSteps loopTrace)
    (capacity : s.place.required ≤ s.place.outputCapacity)
    (memory : ∀ a, ¬Writable s a → finish.mem.read a = s.cpu.mem.read a) :
    Footprint s {s with cpu := finish} (guardedTrace s.place ++ initTrace s.place ++ loopTrace ++ successTail s.place) := by
  have enough : 24 ≤ s.place.outputCapacity := by unfold Placement.required at capacity; omega
  apply footprint_from_scope run _ _ memory
  · exact (((guarded_scope.weaken (fun _ h => .inl h) (fun _ h => h)).append
      ((initialization_scope capacity).weaken (fun _ h => h.elim) (fun _ h => h))).append loop.scope).append
      ((success_tail_scope enough).weaken (fun _ h => finish_readable h) (fun _ h => h))
  · have guardedHistory : ReadHistory (Borrowed s) (guardedTrace s.place) :=
      ReadHistory.from_bounds guarded_scope (fun _ h => h)
    have initialized : ReadHistory (KnownAfter (Borrowed s) (guardedTrace s.place)) (initTrace s.place) :=
      ReadHistory.from_bounds (initialization_scope capacity) (fun _ h => h.elim)
    have initialHistory := guardedHistory.append initialized
    have cycles := loop.history (known := KnownAfter (Borrowed s) (guardedTrace s.place ++ initTrace s.place))
      (fun _ read => .inl read)
      (fun _ word => .inr (WrittenBytes.append.mpr (.inr (init_cursor_seed word))))
    have beforeFinish := initialHistory.append cycles
    apply beforeFinish.append
    exact success_tail_history enough
      (fun _ bank => WrittenBytes.append.mpr (.inl (WrittenBytes.append.mpr (.inl (guarded_bank_seed bank)))))
      (fun _ cursor => WrittenBytes.append.mpr (.inl (WrittenBytes.append.mpr (.inr (init_cursor_seed cursor)))))

theorem successful_reference {s : Invocation} {finish terminal : Cpu} {elements : List UInt8}
    (success : refused s.place = none) (fits : s.place.input.size < 2 ^ 32)
    (loop : LoopState s terminal s.place.input.size elements)
    (status : finish.regs.rax = 0#64)
    (capWord : finish.mem.readSize .q s.place.target = s.cpu.mem.readSize .q s.place.target)
    (offset : finish.mem.readSize .q (s.place.target + 8#64) = 24#64)
    (num : outputCount {s with cpu := finish} = (producedBytes s.place elements).length)
    (bytes : outputBytes {s with cpu := finish} = producedBytes s.place elements) :
    Reference s {s with cpu := finish} := by
  unfold Reference
  rw [success]
  refine ⟨capWord, status, offset, ?_, ?_, ?_⟩
  · rw [num]
    simpa using loop.bound
  · rw [num]
    exact loop.capacity
  · rw [bytes, producedBytes, prefixBytes]
    have chunks := loop.young
    rw [inputPrefix_end] at chunks
    have bounded : s.place.input.size ≤ maxUncompressedLength := by
      unfold maxUncompressedLength
      omega
    exact chunks.whole bounded

theorem complete {s : Invocation} (entry : Entry s) :
    ∃ finish steps trace, Complete s finish steps trace := by
  obtain ⟨marked, guardedSteps, guarded, guardedBound, pc, front⟩ := replay_prelude entry
  by_cases oversized : 2 ^ 32 ≤ s.place.input.size
  · have route : refused s.place = some .tooLarge := by simp [refused, oversized]
    have atRefusal : marked.rip = s.place.code + 243#64 := by simpa [guardedPC, route] using pc
    obtain ⟨finish, tail, abi, memory, status⟩ := replay_finish_large entry front atRefusal
    have ran := guarded.append tail
    refine ⟨finish, guardedSteps + 9, _, ⟨ran, instruction_bound (by omega), ?_, ?_, abi, .large route⟩⟩
    · exact refusal_reference entry route status memory
    · exact refusal_footprint entry ran large_tail_scope memory
  · by_cases insufficient : s.place.scratchCapacity < 32776 ∨ s.place.outputCapacity < s.place.required
    · have route : refused s.place = some .bufferTooSmall := by
        unfold refused
        rw [ite_eq_right oversized]
        exact ite_eq_left insufficient
      have atRefusal : marked.rip = s.place.code + 236#64 := by simpa [guardedPC, route] using pc
      obtain ⟨finish, tail, abi, memory, status⟩ := replay_finish_short entry front atRefusal
      have ran := guarded.append tail
      refine ⟨finish, guardedSteps + 10, _, ⟨ran, instruction_bound (by omega), ?_, ?_, abi, .short route⟩⟩
      · exact refusal_reference entry route status memory
      · exact refusal_footprint entry ran short_tail_scope memory
    · have route : refused s.place = none := by
        unfold refused
        rw [ite_eq_right oversized]
        exact ite_eq_right insufficient
      have entrySize : s.place.input.size < 2 ^ 32 := Nat.lt_of_not_ge oversized
      have scratch : 32776 ≤ s.place.scratchCapacity := by omega
      have capacity : s.place.required ≤ s.place.outputCapacity := by omega
      have atInit : marked.rip = s.place.code + 102#64 := by simpa [guardedPC, route] using pc
      obtain ⟨initial, initSteps, setup, setupBound, firstState⟩ :=
        replay_initialize entry front atInit entrySize capacity
      obtain ⟨terminal, elements, loopSteps, repeated, loop⟩ := replay_all_chunks entry firstState scratch capacity
      have endState := loop.final_state
      obtain ⟨finish, tail, abi, status, cap, offset, count, bytes, memory⟩ :=
        replay_finish_success entry endState scratch
      have ran := ((guarded.append setup).append loop.path).append tail
      have loopBudget := loop.bounded
      refine ⟨finish, guardedSteps + initSteps + loopSteps + 17, _, ⟨ran, instruction_bound (by omega),
        successful_reference route entrySize endState status cap offset count bytes,
        successful_footprint ran loop capacity memory, abi, .success route loop bytes count⟩⟩

theorem Entry.stop {s : Invocation} (entry : Entry s) {t : Cpu} (returned : t.rip = s.place.caller) :
    linkedStep s.place.code t = none := by
  apply linked_stop
  · intro i fits pc
    apply entry.outsideReturn s.place.wrapper (by simp [Placement.codeRegions])
    exact ⟨i, fits, returned.symm.trans pc⟩
  · intro i fits pc
    apply entry.outsideReturn s.place.encoder (by simp [Placement.codeRegions])
    exact ⟨i, fits, returned.symm.trans pc⟩

theorem complete_unique {s t : Invocation} (entry : Entry s) {n : Nat} {trace : List Access}
    (r : Runs s t n trace) : Complete s t.cpu n trace := by
  obtain ⟨final, cost, log, model⟩ := complete entry
  obtain ⟨same, sameCost, sameTrace⟩ := r.2.2.unique model.path (entry.stop r.2.1) (entry.stop model.abi.1)
  rwa [same, sameCost, sameTrace]

end Snappy.Compress.X86_64
