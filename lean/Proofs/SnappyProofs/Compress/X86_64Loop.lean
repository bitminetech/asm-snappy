import SnappyProofs.Compress.X86_64ChunkStep

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access ContainsByte DataTrace KnownAfter ReadHistory callRetirementBound)

set_option maxRecDepth 32768
set_option maxHeartbeats 15000000

def remainingCalls (p : Placement) (position : Nat) : Nat :=
  (p.input.size - position + 65535) / 65536

theorem remaining_calls_progress {p : Placement} {position : Nat} (more : position < p.input.size) :
    remainingCalls p (position + chunkSize p position) + 1 = remainingCalls p position := by
  unfold remainingCalls chunkSize
  by_cases short : p.input.size - position < 65536
  · rw [Nat.min_eq_left (by omega)]
    omega
  · rw [Nat.min_eq_right (by omega)]
    omega

def maxChunkSteps : Nat := 16 + callRetirementBound 65536

inductive LoopReplay (s : Invocation) :
    Cpu → Nat → List UInt8 → Cpu → List UInt8 → Nat → List Access → Prop where
  | done (stop : position = s.place.input.size) (finalState : LoopState s cpu position elements) :
      LoopReplay s cpu position elements cpu elements 0 []
  | more {before mid finish : Cpu} {position : Nat} {elements last : List UInt8} {data : ByteArray}
      {localSteps restSteps : Nat} {localTrace restTrace : List Access}
      (remaining : position < s.place.input.size)
      (once : ChunkTransition s before mid position elements data localSteps localTrace)
      (rest : LoopReplay s mid (position + chunkSize s.place position) (elements ++ data.toList)
        finish last restSteps restTrace) :
      LoopReplay s before position elements finish last (localSteps + restSteps) (localTrace ++ restTrace)

theorem LoopReplay.path {s : Invocation} {before finish : Cpu} {position : Nat} {elements last : List UInt8}
    {steps : Nat} {trace : List Access} (run : LoopReplay s before position elements finish last steps trace) :
    Path s.place.code before finish steps trace := by
  induction run with
  | done => exact .done _
  | more _ once _ ih => exact once.path.append ih

theorem LoopReplay.final_state {s : Invocation} {before finish : Cpu} {position : Nat} {elements last : List UInt8}
    {steps : Nat} {trace : List Access} (run : LoopReplay s before position elements finish last steps trace) :
    LoopState s finish s.place.input.size last := by
  induction run with
  | done final state => exact final ▸ state
  | more _ _ _ ih => exact ih

theorem LoopReplay.bounded {s : Invocation} {before finish : Cpu} {position : Nat} {elements last : List UInt8}
    {steps : Nat} {trace : List Access} (run : LoopReplay s before position elements finish last steps trace) :
    steps ≤ remainingCalls s.place position * maxChunkSteps := by
  induction run with
  | done => omega
  | @more a b c i pre post data n k l r held first _ ih =>
    rw [← remaining_calls_progress held, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact Nat.add_le_add ih first.budget

theorem LoopReplay.scope {s : Invocation} {before finish : Cpu} {position : Nat} {elements last : List UInt8}
    {steps : Nat} {trace : List Access} (run : LoopReplay s before position elements finish last steps trace) :
    DataTrace (fun address => Borrowed s address ∨ Writable s address) (Writable s) trace := by
  induction run with
  | done => exact DataTrace.empty _ _
  | more _ first _ ih => exact first.scope.append ih

theorem LoopReplay.history {s : Invocation} {before finish : Cpu} {position : Nat} {elements last : List UInt8}
    {steps : Nat} {trace : List Access} (run : LoopReplay s before position elements finish last steps trace)
    {known : Val → Prop} (source : ∀ a, Borrowed s a → known a)
    (cursor : ∀ a, ContainsByte s.place.localBase 8 a → known a) :
    ReadHistory known trace := by
  induction run generalizing known with
  | done => exact .nil _
  | more _ first _ ih =>
    exact (first.history _ ⟨source, cursor⟩).append
      (ih (fun a h => .inl (source a h)) (fun a h => .inl (cursor a h)))

theorem replay_all_chunks {s : Invocation} (entry : Entry s) {cpu : Cpu} {position : Nat}
    {elements : List UInt8} (state : LoopState s cpu position elements)
    (scratch : 32776 ≤ s.place.scratchCapacity) (capacity : s.place.required ≤ s.place.outputCapacity) :
    ∃ finish last steps trace, LoopReplay s cpu position elements finish last steps trace := by
  by_cases more : position < s.place.input.size
  · obtain ⟨next, data, n, head, ⟨one⟩⟩ := replay_one_chunk entry state more scratch capacity
    obtain ⟨finish, last, rest, tail, replayed⟩ := replay_all_chunks entry one.nextState scratch capacity
    exact ⟨finish, last, n + rest, head ++ tail, .more more one replayed⟩
  · have result : position = s.place.input.size := by have := state.processed; omega
    exact ⟨cpu, elements, 0, [], .done result state⟩
termination_by s.place.input.size - position
decreasing_by
  have progress := chunk_positive more
  have stays := chunk_fits state.processed
  omega

end Snappy.Compress.X86_64
