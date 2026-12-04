import SnappyProofs.FrameUncompress.X86_64Compressed
import SnappyProofs.FrameUncompress.X86_64RawLimits
import SnappyProofs.FrameUncompress.X86_64LoopMemory
import SnappyProofs.FrameUncompress.X86_64DataBodyPublic

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access Region)
open Snappy.GetUncompressedLength.X86_64 (containsTrans)

def dataPayload (p : Placement) (packed : Bool) (offset width slack : Nat) :
    Except SnappyReference.Refusal ByteArray :=
  if packed then compressedPayload slack (inputPart p offset width)
  else match rawLimitError width slack with
    | none => .ok (rawBytes p offset width)
    | some why => .error why.reason

structure DataBodyReady (start : Invocation) (s : Cpu) (packed : Bool)
    (consumed produced offset width : Nat) : Prop where
  pc : s.rip = start.place.code + (if packed then 299#64 else 213#64)
  live : s.ms = none
  direction : s.flags.df = false
  cells : CellFrame start s.mem
  values : CursorValues start s consumed produced
  source : s.regs.rsi = start.place.data + BitVec.ofNat 64 offset
  length : s.regs.rdi.toNat = width
  slack : s.regs.r8.toNat = start.place.length - produced
  inputFits : offset + width ≤ start.place.bytes.size
  outputFits : produced ≤ start.place.length
  capacity : 24 + start.place.length ≤ start.place.capacity

structure DataBodyResult (start : Invocation) (s final : Cpu) (produced : Nat)
    (outcome : Except SnappyReference.Refusal ByteArray) : Prop where
  cells : CellFrame start final.mem
  live : final.ms = none
  cursor : SameCursor s final
  outside : ∀ addr, ¬(⟨start.place.frameStart, 40⟩ : Region).contains addr 1 →
    ¬(⟨rawDest start.place produced, start.place.length - produced⟩ : Region).contains addr 1 →
      final.mem.read addr = s.mem.read addr
  result : match outcome with
    | .ok bytes => Checksum.Setup start final (rawDest start.place produced) bytes
    | .error .chunkLength => final.rip = start.place.code + 526#64
    | .error .tooLong => final.rip = start.place.code + 547#64
    | .error _ => final.rip = start.place.code + 498#64

set_option maxRecDepth 25000 in
theorem DataBodyResult.outsideWord {start : Invocation} (entry : Entry start) {s final : Cpu}
    {produced : Nat} {result : Except SnappyReference.Refusal ByteArray}
    (body : DataBodyResult start s final produced result)
    (fitOutput : 24 + produced + (start.place.length - produced) ≤ start.place.capacity)
    {offset : Nat} {size : Size} (away : 40 ≤ offset) (fits : offset + size.bytes ≤ 112) :
    final.mem.readSize size (start.place.frameStart + BitVec.ofNat 64 offset) =
      s.mem.readSize size (start.place.frameStart + BitVec.ofNat 64 offset) := by
  have positive : 0 < size.bytes := by cases size <;> decide
  have interior := localOwned entry (offset := offset) fits positive
  have scratch := entry.mutableValid (region := start.place.scratch) (by simp [Placement.mutable])
  have span := Snappy.GetUncompressedLength.X86_64.validSubregion (inner := localSlot start.place offset size.bytes)
    scratch interior
  have outsideWork : (⟨start.place.frameStart, 40⟩ : Region).disjoint (localSlot start.place offset size.bytes) := by
    simpa only [localSlot, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      localSeparate entry (left := 0) (right := offset) (m := 40) (n := size.bytes) (by decide) (by omega) (.inl away)
  have separate := (List.pairwise_cons.mp entry.disjointOwned).1 start.place.outputBytes (by simp)
  have output := outputPartContains entry fitOutput
  apply Mem.readN_congr
  intro i bound
  have byte := laneInRegion span (base := (localSlot start.place offset size.bytes).base)
    (by exact ⟨Nat.le_refl _, Nat.le_refl _⟩) bound
  exact body.outside _ (fun localTouch => Snappy.ReadLength.X86_64.distinctAddresses outsideWork localTouch byte)
    (fun outputTouch => Snappy.ReadLength.X86_64.distinctAddresses separate (containsTrans interior byte)
      (containsTrans output outputTouch))

set_option maxRecDepth 27000 in
set_option maxHeartbeats 16000000 in
theorem replayDataBodyDetailed {start : Invocation} (entry : Entry start) {s : Cpu}
    {consumed produced offset width : Nat} {packed : Bool}
    (ready : DataBodyReady start s packed consumed produced offset width) :
    ∃ final trace, Path start.place.code trace s final ∧
      trace.length ≤ 556 * width + 127 ∧
      DataBodyResult start s final produced (dataPayload start.place packed offset width (start.place.length - produced)) ∧
      DataPayloadSchedule start packed offset width produced trace := by
  cases packed
  · let slack := start.place.length - produced
    obtain ⟨a, p0, limits⟩ := replayRawLimits entry ready.pc ready.live ready.cells ready.length ready.slack
    have value := ready.values.keep (SameCursor.regs limits.regs)
    have aCells := limits.memory.symm ▸ ready.cells
    cases rejection : rawLimitError width slack with
    | some why =>
      have valid : why = .chunkLength ∨ why = .longOutput := by
        unfold rawLimitError at rejection
        split at rejection
        · exact .inl (Option.some.inj rejection).symm
        · split at rejection
          · exact .inr (Option.some.inj rejection).symm
          · contradiction
      have used : (rawLimitEvents start.place width).length ≤ 4 := by
        unfold rawLimitEvents DataGate.events
        split <;> simp
      refine ⟨a, _, p0, by omega, ⟨aCells, limits.live, SameCursor.regs limits.regs,
        fun addr _ _ => congrArg (fun m : Mem => m.read addr) limits.memory, ?_⟩, ?_⟩
      · have pc := limits.pc
        change a.rip = start.place.code + (match rawLimitError width slack with
          | none => 235#64 | some refused => BitVec.ofNat 64 refused.offset) at pc
        rw [rejection] at pc
        change (match (match rawLimitError width slack with
          | none => Except.ok (rawBytes start.place offset width)
          | some reason => Except.error reason.reason) with
          | .ok bytes => Checksum.Setup start a (rawDest start.place produced) bytes
          | .error .chunkLength => a.rip = start.place.code + 526#64
          | .error .tooLong => a.rip = start.place.code + 547#64
          | .error _ => a.rip = start.place.code + 498#64)
        rw [rejection]
        rcases valid with rfl | rfl <;> exact pc
      · change _ = rawLimitEvents start.place width ++
          (match rawLimitError width slack with | none => rawBodyEvents start.place offset width produced | some _ => [])
        rw [rejection]
        simp
    | none =>
      have aPC : a.rip = start.place.code + 235#64 := by
        have pc := limits.pc
        change a.rip = start.place.code + (match rawLimitError width slack with
          | none => 235#64 | some refused => BitVec.ofNat 64 refused.offset) at pc
        rwa [rejection] at pc
      have max : width ≤ slack := by
        unfold rawLimitError at rejection
        split at rejection
        · contradiction
        split at rejection
        · contradiction
        · omega
      have cap := ready.capacity
      have count := ready.outputFits
      obtain ⟨final, p1, copied, kept, outside⟩ := replayRawBody entry (offset := offset) (width := width)
        ⟨aPC, limits.live, aCells, value, by rw [limits.regs]; exact ready.source,
          by rw [limits.regs]; exact ready.length, ready.inputFits, by omega⟩
      have bounds : (rawCopyEvents start.place (start.place.data + BitVec.ofNat 64 offset)
          (rawDest start.place produced) width).length ≤ 9 * width + 4 := by
        have words (w : CopyWidth) (n : Nat) (src dst : Val) :
            (w.loopEvents start.place src dst n).length = 8 * n + 2 := by
          induction n generalizing src dst with
          | zero => rfl
          | succ n ih =>
            rw [CopyWidth.loopEvents, List.length_append, ih]
            cases w <;> simp [CopyWidth.iterationEvents, CopyWidth.guardEvents, CopyWidth.dataEvents,
              CopyWidth.advanceEvents] <;> omega
        unfold rawCopyEvents
        rw [List.length_append, words, words]
        omega
      have gateLength : (rawLimitEvents start.place width).length ≤ 4 := by
        unfold rawLimitEvents DataGate.events
        split <;> simp
      refine ⟨final, _, p0.append p1, ?_, ⟨copied.memory, copied.live, (SameCursor.regs limits.regs).trans kept, ?_, ?_⟩, ?_⟩
      · simp only [List.length_append, rawBodyEvents, rawSetupEvents, List.length_cons, List.length_nil]
        omega
      · intro addr stack payload
        have unchanged := outside addr (fun hit => stack (Snappy.GetUncompressedLength.X86_64.containsTrans
          (compressedWordInside entry (offset := 24) (by decide)) hit))
          (fun hit => stack (Snappy.GetUncompressedLength.X86_64.containsTrans
            (compressedWordInside entry (offset := 32) (by decide)) hit))
          (fun hit => payload ⟨hit.1, Nat.le_trans hit.2 (Nat.add_le_add_left max _)⟩)
        exact unchanged.trans (congrArg (fun m : Mem => m.read addr) limits.memory)
      · change (match (match rawLimitError width slack with
          | none => Except.ok (rawBytes start.place offset width)
          | some reason => Except.error reason.reason) with
          | .ok bytes => Checksum.Setup start final (rawDest start.place produced) bytes
          | .error .chunkLength => final.rip = start.place.code + 526#64
          | .error .tooLong => final.rip = start.place.code + 547#64
          | .error _ => final.rip = start.place.code + 498#64)
        rw [rejection]
        exact copied
      · change _ = rawLimitEvents start.place width ++
          (match rawLimitError width slack with | none => rawBodyEvents start.place offset width produced | some _ => [])
        rw [rejection]
  · let encoded := inputPart start.place offset width
    have length := inputPartLength ready.inputFits
    have want : produced + (start.place.length - produced) = start.place.length := by
      have := ready.outputFits
      omega
    have finite : start.place.length < 2 ^ 64 := by
      have range := s.regs.r13.isLt
      rwa [ready.values.target] at range
    have cap := ready.capacity
    have spans : 24 + produced + (start.place.length - produced) ≤ start.place.capacity := by omega
    have descriptor : CompressedReady start s offset encoded produced (start.place.length - produced) := by
      refine ⟨⟨ready.pc, ready.live, ready.direction, ready.cells, ready.values.stack, ready.source,
        ?_, ?_, fun _ _ selected => inputPartValues selected⟩,
        ready.values.producedWord, ?_, ready.values.output, ?_, outputPartContains entry spans⟩
      · rw [show encoded.length = width from length, ready.length]
      · rw [show encoded.length = width from length]
        exact ready.inputFits
      · rw [want]
        exact ready.values.targetWord
      · rwa [want]
    obtain ⟨final, trace, ran, steps, result, schedule, _⟩ := replayCompressedDetailed entry descriptor
    have fixed : SameCursor s final := by
      intro r allowed
      cases r <;> try contradiction
      case rbx => exact congrArg (·.1) result.kept
      case rbp => exact congrArg (·.2.1) result.kept
      case r12 => exact congrArg (·.2.2.1) result.kept
      case r13 => exact congrArg (·.2.2.2.1) result.kept
      case r14 => exact congrArg (·.2.2.2.2.1) result.kept
      case r15 => exact congrArg (·.2.2.2.2.2.1) result.kept
      case rsp => exact result.stack.trans ready.values.stack.symm
    refine ⟨final, trace, ran, ?_, ⟨result.memory, result.live, fixed, result.outside, result.result⟩, schedule⟩
    rwa [show encoded.length = width from length] at steps

theorem replayDataBody {start : Invocation} (entry : Entry start) {s : Cpu}
    {consumed produced offset width : Nat} {packed : Bool}
    (ready : DataBodyReady start s packed consumed produced offset width) :
    ∃ final trace, Path start.place.code trace s final ∧
      trace.length ≤ 556 * width + 127 ∧
      DataBodyResult start s final produced (dataPayload start.place packed offset width (start.place.length - produced)) := by
  obtain ⟨final, trace, path, length, value, _⟩ := replayDataBodyDetailed entry ready
  exact ⟨final, trace, path, length, value⟩

end Snappy.FrameUncompress.X86_64
