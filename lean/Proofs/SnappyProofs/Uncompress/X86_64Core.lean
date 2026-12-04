import SnappyProofs.Uncompress.X86_64DecodeFinish
import SnappyProofs.Uncompress.X86_64DecoderReplay

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access CallState containsOffset readAfterStore)
open Snappy.GetUncompressedLength.X86_64 (validSubregion containsTrans sameMachineFrame)

private theorem scratch_valid {s : Invocation} (entry : Entry s) : s.place.scratch.valid := by
  apply validSubregion (inner := s.place.scratch) entry.stackValid
  change s.place.frame.toNat ≤ s.place.frame.toNat ∧
    s.place.frame.toNat + 48 ≤ s.place.frame.toNat + 56
  omega

theorem protected_stack_store {s : Invocation} (entry : Entry s) {memory : Mem} {writes : List (Nat × Val)}
    (bounded : ∀ row ∈ writes, row.1 + 8 ≤ 48) {address : Val}
    (outside : ¬ s.place.scratch.contains address 1) :
    (storeStack s.place memory writes).read address = memory.read address := by
  induction writes generalizing memory with
  | nil => rfl
  | cons row rest ih =>
    change (storeStack s.place (memory.writeSize .q (s.place.slot row.1) row.2) rest).read address = _
    rw [ih (by intro r member; exact bounded r (List.mem_cons_of_mem _ member))]
    apply readAfterStore
    intro lane within equal
    change lane < 8 at within
    have fit := bounded row List.mem_cons_self
    have inside := containsOffset (scratch_valid entry) (offset := row.1+lane) (width := 1)
      (by change row.1 + lane + 1 ≤ 48; omega) (by decide)
    change s.place.scratch.contains (s.place.slot (row.1+lane)) 1 at inside
    rw [← slot_add] at inside
    exact outside (equal.symm ▸ inside)

private theorem reader_scratch_bounds (s : Invocation) : ∀ row ∈ readerMemoryWrites s, row.1 + 8 ≤ 48 := by
  intro row member
  rcases List.mem_append.mp member with setup | reader
  · simp only [setupWrites, List.mem_cons, List.not_mem_nil, or_false] at setup
    rcases setup with rfl | rfl | rfl | rfl <;> simp
  · unfold readerWrites at reader
    split at reader
    · cases reader
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at reader
      rcases reader with rfl | rfl <;> simp

private theorem decoder_scratch_bounds (s : Invocation) (n used : Nat) :
    ∀ row ∈ decoderSlots s n used, row.1 + 8 ≤ 48 := by
  intro row member
  simp only [decoderSlots, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;> simp

inductive TraceLayout (s : Invocation) : List (List Access) → Prop where
  | malformed {reader : CallState} {cpu : Cpu} {count : Nat} {initial guarded}
      (read : ReadTransition s reader count initial) (guard : GuardRun s reader cpu guarded)
      (parsed : SnappyReference.readLength s.place.bytes = none) :
      TraceLayout s (frontTrace s ++ initial ++ guarded ++ refusalTrace s .corrupt)
  | inadequate {reader : CallState} {cpu : Cpu} {count n used : Nat} {initial guarded}
      (read : ReadTransition s reader count initial) (guard : GuardRun s reader cpu guarded)
      (parsed : SnappyReference.readLength s.place.bytes = some (n, used))
      (small : s.place.capacity < 24 + n) :
      TraceLayout s (frontTrace s ++ initial ++ guarded ++ refusalTrace s .bufferTooSmall)
  | decoded {reader : CallState} {cpu : Cpu} {count n used decoderSteps : Nat} {initial guarded}
      {decoded : Snappy.UncompressBlock.X86_64.CallState} {inside tail}
      (read : ReadTransition s reader count initial) (guard : GuardRun s reader cpu guarded)
      (parsed : SnappyReference.readLength s.place.bytes = some (n, used))
      (ready : GuardReady s reader cpu n used)
      (entryLayout : DecoderLayout s cpu n used)
      (call : DecodeTransition (decoderState s (decoderPreparation cpu)) decoded decoderSteps inside)
      (shape : tail = decoderCheckTrace decoded.cpu ++
        (if decoded.cpu.regs.rax = 0#64 then publishTrace s.place.code (s.place.slot 8) s.place.output else []) ++
        restoreTrace s.place.code (s.place.slot 8)) :
      TraceLayout s (frontTrace s ++ initial ++ guarded ++ preparationTrace cpu ++ decoderEvents inside ++ tail)

structure Complete (s : Invocation) (finish : Cpu) (trace : List (List Access)) : Prop where
  replay : Path s.place.code trace s.cpu finish
  running : finish.ms = none
  bounded : trace.length ≤ expected.bound s
  reference : ReferenceAt s finish
  abi : ABI s {s with cpu := finish}
  effects : Effects s {s with cpu := finish}
  protectedMemory : ∀ address, WritableOutside s address → finish.mem.read address = s.cpu.mem.read address
  shape : TraceLayout s trace

set_option maxHeartbeats 4400000 in
theorem complete (verified : CalleeProofs) {s : Invocation} (entry : Entry s) :
    ∃ finish trace, Complete s finish trace := by
  obtain ⟨reader, readCount, readTrace, read, beginning⟩ := invoke_reader verified.reader entry
  obtain ⟨cpu, guardTrace, guard⟩ := replay_guards entry read
  have joined := beginning.append guard.replay
  have startBound : (frontTrace s).length = 11 := by change 11 = 11; rfl
  have readerBound : readTrace.length ≤ 89 := by rw [read.live.2.2.1]; exact read.bounded
  have guardBound := guard.bound
  have returning_capacity := capacity_word entry read.reference
  have initialMemory := readerMemory entry read.reference
  have readerOutside (address : Val) (outside : ¬s.place.scratch.contains address 1) :
      reader.cpu.mem.read address = s.cpu.mem.read address := by
    rw [initialMemory]
    exact protected_stack_store entry (reader_scratch_bounds s) outside
  cases guard.route with
  | corrupt parsed pc status =>
    obtain ⟨⟨finish, tail, suffix, running, abi, effects, result, memory, tailBound, tailShape⟩⟩ :=
      finish_corrupt entry read guard pc status
    refine ⟨finish, _, ⟨joined.append suffix, running, ?_, ?_, abi, effects, ?_, ?_⟩⟩
    · simp only [List.length_append, startBound]
      change 11 + readTrace.length + guardTrace.length + tail.length ≤ 143 + 556 * s.place.bytes.length
      omega
    · unfold ReferenceAt
      rw [wrapper_corrupt parsed, memory, guard.memory]
      exact ⟨returning_capacity, result⟩
    · intro address outside
      rw [memory, guard.memory]
      exact readerOutside address (fun overlap => outside (.inl overlap))
    · rw [tailShape]
      exact .malformed read guard parsed
  | @short n used parsed shortage pc =>
    obtain ⟨⟨finish, tail, suffix, running, abi, effects, result, memory, tailBound, tailShape⟩⟩ :=
      finish_short entry read guard pc
    refine ⟨finish, _, ⟨joined.append suffix, running, ?_, ?_, abi, effects, ?_, ?_⟩⟩
    · simp only [List.length_append, startBound]
      change 11 + readTrace.length + guardTrace.length + tail.length ≤ 143 + 556 * s.place.bytes.length
      omega
    · unfold ReferenceAt
      rw [wrapper_reference parsed, ite_eq_left shortage, memory, guard.memory]
      exact ⟨returning_capacity, result⟩
    · intro address outside
      rw [memory, guard.memory]
      exact readerOutside address (fun overlap => outside (.inl overlap))
    · rw [tailShape]
      exact .inadequate read guard parsed shortage
  | @decode n used parsed ready =>
    have layout := decoder_layout entry ready parsed read.reference
    have target : cpu.rip + 0xfffffffffffff8da#64 = decoderBase s.place.code := by
      rw [ready.pc, decoder_enter_address]
    have mapped : canonical (decoderBase s.place.code) = true := by
      simpa using entry.layout.decoderValid.2 0 (by change 0 < 385; decide)
    have readyFrame := ((reader_machine_frame entry read).trans guard.frame).trans
      (preparation_machine_frame cpu ready.running _ target mapped)
    have direction : (decoderPreparation cpu).flags.df = false :=
      readyFrame.2.2.2.2.2.1.trans entry.direction
    have grants := enter_decoder entry ready layout parsed read.reference direction
    have setup := replay_prepare_decoder entry ready layout read.reference
    obtain ⟨decoded, decodeCount, decodeTrace, call, raw⟩ :=
      invoke_decoder verified entry.layout grants layout.pc
    obtain ⟨finish, tail, done⟩ := finish_decoder entry ready layout parsed read.reference readyFrame call
    have decodeBound : (decoderEvents decodeTrace).length ≤ 556 * s.place.bytes.length + 13 := by
      have bound := call.bound
      change decodeCount ≤ 556 * Snappy.UncompressBlock.X86_64.sourceSize (decoderPreparation cpu) + 13 at bound
      rw [layout.inputSize, call.runs.2.1] at bound
      unfold decoderEvents
      simp only [List.length_map]
      omega
    have setupLength : (preparationTrace cpu).length = 8 := by simp [preparationTrace]
    have tailBound : tail.length ≤ 10 := by
      rw [done.shape]
      split <;> (first | simp [decoderCheckTrace, publishTrace, restoreTrace])
    refine ⟨finish, _, ⟨(((joined.append setup).append raw).append done.replay), done.running,
      ?_, done.reference, done.abi, done.effects, ?_, .decoded read guard parsed ready layout call done.shape⟩⟩
    · simp only [List.length_append, startBound, setupLength]
      change 11 + readTrace.length + guardTrace.length + 8 + (decoderEvents decodeTrace).length + tail.length ≤
        143 + 556 * s.place.bytes.length
      omega
    · intro address outside
      have noOutput : ¬ s.place.outputRegion.contains address 1 := fun overlap => outside (.inr overlap)
      have noStack : ¬ s.place.scratch.contains address 1 := fun overlap => outside (.inl overlap)
      have excluded : ¬ Snappy.UncompressBlock.X86_64.OutputByte (decoderPreparation cpu) address :=
        fun overlap => noOutput (containsTrans (output_slice_inside entry ready.capacity)
          (decoder_output_contains entry ready layout overlap))
      have preserved := call.effects.1.read_eq address excluded
      change decoded.cpu.mem.read address = (decoderPreparation cpu).mem.read address at preserved
      rw [done.preserves address noOutput, preserved, layout.written, ready.memory,
        protected_stack_store entry (decoder_scratch_bounds s n used) noStack]
      exact readerOutside address noStack

theorem as_runs {s : Invocation} {finish : Cpu} {trace : List (List Access)} (done : Complete s finish trace) :
    Runs s {s with cpu := finish} trace.length trace :=
  ⟨rfl, rfl, rfl, done.abi.1, done.running, done.replay⟩

end Snappy.Uncompress.X86_64
