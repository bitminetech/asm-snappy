import SnappyProofs.CompressBlock.RISCV64MatchStep

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)

set_option maxHeartbeats 13000000

def extensionTrace (start : Call) : Nat → Nat → Nat → List Event
  | 0, x, y => extensionCheck start :: if y = start.input.length then [] else compareEvents start x y
  | added + 1, x, y => (extensionCheck start :: compareEvents start x y ++ incEvents start) ++
      extensionTrace start added (x + 1) (y + 1)

structure Extended (start : Call) (before after : Cursor start) (prior current added : Nat) (trace : List Event) :
    Prop where
  ran : Path image start.code trace before.machine after.machine
  bound : trace.length ≤ 9 * (start.input.length - current + 1)
  valid : current + added ≤ start.input.length
  pc : after.cpu.pc = start.code + 442#64
  cursor : after.cpu.reg 25 = BitVec.ofNat 64 (current + added)
  matched : ∀ i < added,
    start.memory.read8 (start.source + BitVec.ofNat 64 (prior + i)) =
      start.memory.read8 (start.source + BitVec.ofNat 64 (current + i))
  kept : ∀ r, ExtensionKeeps r → after.cpu.reg r = before.cpu.reg r
  memory : after.memory = before.memory
  acquired : ∀ past, OwnsEvents (fun loc => Borrowed start loc 1) past trace
  maximal : current + added = start.input.length ∨
    start.memory.read8 (start.source + BitVec.ofNat 64 (prior + added)) ≠
      start.memory.read8 (start.source + BitVec.ofNat 64 (current + added))
  exactTrace : trace = extensionTrace start added prior current

/-- Match extension terminates after consuming only equal input pairs.
The final unequal pair, or the end check, contributes no match bytes. -/
theorem extendFrom {start : Call} (entry : Entry image start) (c : Cursor start)
    (prior current fuel : Nat) (count : current + fuel = start.input.length)
    (position : MatchPosition start c prior current) (earlier : prior < current) :
    ∃ after : Cursor start, ∃ trace added, Extended start c after prior current added trace := by
  induction fuel generalizing c prior current with
  | zero =>
    obtain ⟨after, trace, step, finished | more⟩ := matchStep entry c prior current position earlier (by omega)
    · refine ⟨after, trace, 0, ⟨step.path, ?_, by omega, finished.1, ?_, ?_, step.unchanged, step.memory, step.acquired, ?_, ?_⟩⟩
      · have bound := step.steps
        omega
      · simpa only [Nat.add_zero] using finished.2.1
      · intro i impossible
        omega
      · simpa only [Nat.add_zero] using finished.2.2
      · rw [step.planned]
        rcases finished.2.2 with endHere | different
        · simp [extensionIteration, extensionTrace, endHere]
        · simp [extensionIteration, extensionTrace, different]
    · have inside := more.2.1
      omega
  | succ fuel ih =>
    obtain ⟨mid, first, step, finished | continued⟩ := matchStep entry c prior current position earlier (by omega)
    · refine ⟨mid, first, 0, ⟨step.path, ?_, by omega, finished.1, ?_, ?_,
        step.unchanged, step.memory, step.acquired, ?_, ?_⟩⟩
      · have steps := step.steps
        omega
      · simpa only [Nat.add_zero] using finished.2.1
      · intro i impossible
        omega
      · simpa only [Nat.add_zero] using finished.2.2
      · rw [step.planned]
        rcases finished.2.2 with endHere | different
        · simp [extensionIteration, extensionTrace, endHere]
        · simp [extensionIteration, extensionTrace, different]
    · obtain ⟨after, rest, added, next⟩ := ih mid (prior + 1) (current + 1)
        (by omega) continued.1 (by omega)
      refine ⟨after, first ++ rest, added + 1, ⟨Path.append step.path next.ran, ?_, ?_, next.pc, ?_, ?_,
        (fun r kept => (next.kept r kept).trans (step.unchanged r kept)), next.memory.trans step.memory, ?_, ?_, ?_⟩⟩
      · rw [List.length_append]
        have firstCost := step.steps
        have restCost := next.bound
        omega
      · have inside := next.valid
        omega
      · have index : current + 1 + added = current + (added + 1) := by omega
        simpa only [index] using next.cursor
      · intro i inside
        cases i with
        | zero =>
          simpa only [Nat.add_zero] using continued.2.2
        | succ i =>
          have proof := next.matched i (by omega)
          rwa [show prior + 1 + i = prior + (i + 1) by omega,
            show current + 1 + i = current + (i + 1) by omega] at proof
      · intro previous
        exact OwnsEvents.append (step.acquired previous) (next.acquired (previous ++ first))

      · have here := next.maximal
        simpa only [show current + 1 + added = current + (added + 1) by omega,
          show prior + 1 + added = prior + (added + 1) by omega] using here
      · rw [step.planned, next.exactTrace]
        simp [extensionIteration, extensionTrace, show current ≠ start.input.length by omega, continued.2.2]

end Snappy.CompressBlock.RISCV64
