import SnappyProofs.Compress.ARM64Dispatch
import SnappyProofs.Compress.ARM64Finish
import SnappyProofs.Compress.ARM64Initialize
import SnappyProofs.Compress.ARM64Refusal

namespace Snappy.Compress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64 (epilogue)
open Snappy.CompressBlock.ARM64 (spanBytes)

def instructionBound (s : Invocation) : Nat := 78 + chunkBound * s.place.input.size

/-- The complete run is defined by actual live fetches from the exact linked
wrapper or compressor image, terminating at the original external link. -/
def Completes (s : Invocation) (after : State) (count : Nat) (trace : List Access) : Prop :=
  ActualPath s.cpu.pc count trace s.cpu after ∧ after.status = .Running ∧ after.pc = s.cpu.readReg64 .lr

def Reference (start : Invocation) (after : State) : Prop :=
  after.mem.read64 start.place.target.base = start.cpu.mem.read64 start.place.target.base ∧
  match refusal start.place with
  | some reason =>
    after.readReg64 .x0 = BitVec.ofNat 64 reason.status ∧
    ∀ a, ¬RegionByte (frameRegion start) a → after.mem.cells a = start.cpu.mem.cells a
  | none =>
    after.readReg64 .x0 = 0#64 ∧ after.mem.read64 (start.place.target.base + 8#64) = 24#64 ∧
    ∃ bytes : List UInt8,
      after.mem.read64 (start.place.target.base + 16#64) = BitVec.ofNat 64 bytes.length ∧
      spanBytes after.mem (outputBody start) bytes.length = bytes ∧
      bytes.length ≤ SnappyReference.blockBound start.place.input.size ∧
      EthLib.Networking.Snappy.decompressToArray bytes = .ok start.place.input

theorem refusal_facts (p : Placement) :
    refusal p = none ∧ p.input.size < 2 ^ 32 ∧ 32776 ≤ p.scratchCapacity ∧
      SnappyReference.byteListHeaderSize + SnappyReference.blockBound p.input.size ≤ p.outputCapacity ∨
    refusal p = some .tooLarge ∨ refusal p = some .bufferTooSmall := by
  unfold refusal
  split
  · exact .inr (.inl rfl)
  · next notLarge =>
    split
    · exact .inr (.inr rfl)
    · next enough =>
      change ¬ 4294967295 < p.input.size at notLarge
      exact .inl ⟨rfl, by omega, by omega, by omega⟩

def refusalSchedule (start : Invocation) : List Access :=
  fetches start.cpu.pc (if refusal start.place = some .tooLarge then [248] else [240, 244]) ++
    stackEpilogue start.cpu.pc (frameRegion start).base

theorem refusal_finish {start : Invocation} (entry : Entry start) {s : State}
    (front : FrontState start s) (atPC : s.pc = dispatchPC start)
    (refused : refusal start.place = some .tooLarge ∨ refusal start.place = some .bufferTooSmall) :
    ∃ after count trace, count ≤ 9 ∧ WrapperSteps start.cpu.pc count trace s after ∧
      after.status = .Running ∧ Reference start after ∧ MemoryKept start after.mem ∧ ReturnedABI start after ∧ trace = refusalSchedule start := by
  obtain ⟨marked, first, _, set, bound, pc, status, mem, sp, live, markedTrace⟩ :
      ∃ marked first events, WrapperSteps start.cpu.pc first events s marked ∧ first ≤ 2 ∧
        marked.pc = restoreEntry start.cpu.pc ∧
        (∀ r, refusal start.place = some r → marked.readReg64 .x0 = BitVec.ofNat 64 r.status) ∧
        marked.mem = s.mem ∧ marked.sp = s.sp ∧ marked.status = s.status ∧
        events = fetches start.cpu.pc (if refusal start.place = some .tooLarge then [248] else [240, 244]) := by
    rcases refused with large | small
    · obtain ⟨after, _, run, pc, status, mem, sp, live, trace⟩ := replay_large_refusal
        (front.memory.wrapper_image entry) front.running (by simpa [dispatchPC, large] using atPC)
      exact ⟨after, 1, _, run, by decide, pc, fun reason same => Option.some.inj (large.symm.trans same) ▸ status,
        mem, sp, live, by simpa [large] using trace⟩
    · obtain ⟨after, _, run, pc, status, mem, sp, live, trace⟩ := replay_buffer_refusal
        (front.memory.wrapper_image entry) front.running (by simpa [dispatchPC, small] using atPC)
      exact ⟨after, 2, _, run, by decide, pc, fun reason same => Option.some.inj (small.symm.trans same) ▸ status,
        mem, sp, live, by simpa [small] using trace⟩
  have m : MemoryKept start marked.mem := mem.symm ▸ front.memory
  obtain ⟨_, restore, abi, restoreTrace⟩ := finish_saved entry pc (live.trans front.running) (sp.trans front.sp)
    m (mem.symm ▸ front.saved) (mem.symm ▸ front.stack_read entry)
  refine ⟨epilogue marked, _, _, by omega, set.append restore, live.trans front.running,
    ⟨m.capacity entry, ?_⟩, m, abi, ?_⟩
  · rcases refused with large | small
    · rw [large]
      exact ⟨status _ large, fun a away => (congrArg (fun memory => Memory.cells memory a)
        (mem.trans front.mem)).trans (prelude_outside a away)⟩
    · rw [small]
      exact ⟨status _ small, fun a away => (congrArg (fun memory => Memory.cells memory a)
        (mem.trans front.mem)).trans (prelude_outside a away)⟩
  · rw [refusalSchedule, markedTrace, restoreTrace]

set_option maxHeartbeats 3500000 in
theorem executes_functionally {start : Invocation} (entry : Entry start) :
    ∃ after count trace, Completes start after count trace ∧ count ≤ instructionBound start ∧
      Reference start after ∧ MemoryKept start after.mem ∧ ReturnedABI start after ∧
      EnvironmentPreserved start.cpu after := by
  obtain ⟨front, steps, _, spent, dispatch, pc, state, _⟩ := replay_dispatch entry
  rcases refusal_facts start.place with ⟨accept, inputFits, scratchFits, outputFits⟩ | refused
  · obtain ⟨loop, initialSteps, _, cost, init, ready, _⟩ :=
      replay_loop_start entry state (by simpa [dispatchPC, accept] using pc) inputFits outputFits
    obtain ⟨last, encoded, inner, _, loopCost, chunks, middle, done⟩ :=
      replay_all_chunks entry ready inputFits scratchFits outputFits
    have count : start.place.input.size ≤ EthLib.Networking.Snappy.maxUncompressedLength := by
      change start.place.input.size ≤ 4294967295
      omega
    obtain ⟨after, _, publication, success, _⟩ := replay_success entry done count outputFits
    have path := (((wrapper_path dispatch).append (wrapper_path init)).append chunks).append (wrapper_path publication)
    have environment := ((dispatch.environment.trans init.environment).trans middle).trans publication.environment
    refine ⟨after, _, _, ⟨path, success.running, success.abi.pc⟩, ?_, ⟨success.memory.capacity entry, ?_⟩,
      success.memory, success.abi, environment⟩
    · unfold instructionBound
      simp only [Nat.sub_zero] at loopCost
      omega
    · rw [accept]
      exact ⟨success.status, success.offset, _, success.length, success.bytes, success.fits, success.refines⟩
  · obtain ⟨after, n, _, cost, body, live, result, kept, abi, _⟩ := refusal_finish entry state pc refused
    refine ⟨after, _, _, ⟨wrapper_path (dispatch.append body), live, abi.pc⟩, ?_, result, kept, abi,
      dispatch.environment.trans body.environment⟩
    unfold instructionBound
    omega

theorem refines_functionally {start : Invocation} (entry : Entry start) {after : State} {count : Nat} {trace : List Access}
    (run : Completes start after count trace) :
    count ≤ instructionBound start ∧ Reference start after ∧ MemoryKept start after.mem ∧ ReturnedABI start after ∧
      EnvironmentPreserved start.cpu after := by
  obtain ⟨verified, steps, observed, checked, bounded, result, kept, abi, effects⟩ := executes_functionally entry
  have outside {s : State} (pc : s.pc = start.cpu.readReg64 .lr) : ¬ CodePC start.cpu.pc s.pc :=
    pc.symm ▸ entry.returnOutside
  obtain ⟨rfl, rfl, _⟩ := run.1.deterministic checked.1 (outside run.2.2) (outside checked.2.2)
  exact ⟨bounded, result, kept, abi, effects⟩

end Snappy.Compress.ARM64
