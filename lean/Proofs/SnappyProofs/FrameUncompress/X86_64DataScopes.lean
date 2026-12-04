import SnappyProofs.FrameUncompress.X86_64RawScopes
import SnappyProofs.FrameUncompress.X86_64DataBody
import SnappyProofs.FrameUncompress.X86_64DataBodyPublic
import SnappyProofs.FrameUncompress.X86_64CompressedChecksumGrants

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)

structure PayloadWritten (p : Placement) (produced : Nat) (bytes : ByteArray) (past : List (List Access)) : Prop where
  pointer : LocalWordWritten p 24 past
  size : LocalWordWritten p 32 past
  output : ∀ i < bytes.size, Written past (rawDest p produced + BitVec.ofNat 64 i)

theorem PayloadWritten.prepend {p : Placement} {produced : Nat} {bytes : ByteArray}
    {trace : List (List Access)} (written : PayloadWritten p produced bytes trace) (past : List (List Access)) :
    PayloadWritten p produced bytes (past ++ trace) :=
  ⟨fun a h => (written.pointer a h).after, fun a h => (written.size a h).after, fun i h => (written.output i h).after⟩

set_option maxRecDepth 25000 in
theorem rawLimitScope {start : Invocation} (entry : Entry start) (past : List (List Access)) (width : Nat) :
    OwnsRows start.place past (rawLimitEvents start.place width) := by
  have fetch {history} (pc len : Nat) (fits : pc + len ≤ 567) (positive : 0 < len) :
      ∀ a ∈ fetchEvent start.place.code pc len, Owned start.place history a := by
    intro a h
    simp only [fetchEvent, List.mem_singleton] at h
    subst a
    exact ownsWrapperFetch entry fits positive
  unfold rawLimitEvents DataGate.events
  by_cases large : 65536 < width
  · simp only [large, ite_true, List.append_nil]
    exact .step (fetch _ _ (by decide) (by decide)) (.step (fetch _ _ (by decide) (by decide)) .empty)
  · simp only [large, ite_false, List.cons_append, List.nil_append]
    exact .step (fetch _ _ (by decide) (by decide)) (.step (fetch _ _ (by decide) (by decide))
      (.step (fetch _ _ (by decide) (by decide)) (.step (fetch _ _ (by decide) (by decide)) .empty)))

set_option maxRecDepth 27000 in
set_option maxHeartbeats 14000000 in
theorem dataPayloadOwned {start : Invocation} (entry : Entry start) {s : Cpu}
    {consumed produced offset width : Nat} {packed : Bool} {trace : List (List Access)}
    (ready : DataBodyReady start s packed consumed produced offset width)
    (plan : DataPayloadSchedule start packed offset width produced trace) :
    (∀ past, OwnsRows start.place past trace) ∧
    (∀ bytes, dataPayload start.place packed offset width (start.place.length - produced) = .ok bytes →
      PayloadWritten start.place produced bytes trace) := by
  cases packed
  · let slack := start.place.length - produced
    change trace = rawLimitEvents start.place width ++
      (match rawLimitError width slack with | none => rawBodyEvents start.place offset width produced | some _ => []) at plan
    cases rejection : rawLimitError width slack with
    | some why =>
      rw [rejection, List.append_nil] at plan
      subst trace
      refine ⟨fun past => rawLimitScope entry past width, ?_⟩
      intro bytes ok
      change (match rawLimitError width slack with
        | none => Except.ok (rawBytes start.place offset width) | some r => Except.error r.reason) = .ok bytes at ok
      rw [rejection] at ok
      contradiction
    | none =>
      rw [rejection] at plan
      subst trace
      have bound : width ≤ slack := by
        unfold rawLimitError at rejection
        split at rejection
        · contradiction
        · split at rejection
          · contradiction
          · omega
      have dest : 24 + produced + width ≤ start.place.capacity := by
        have := ready.outputFits
        have := ready.capacity
        dsimp [slack] at bound
        omega
      refine ⟨fun past => (rawLimitScope entry past width).append
        (rawBodyScope entry _ ready.inputFits dest), ?_⟩
      intro bytes ok
      change (match rawLimitError width slack with
        | none => Except.ok (rawBytes start.place offset width) | some r => Except.error r.reason) = .ok bytes at ok
      rw [rejection] at ok
      have same := Except.ok.inj ok
      subst bytes
      obtain ⟨pointer, size⟩ := rawBodyDescriptorWritten start.place offset width produced
      apply PayloadWritten.prepend
      refine ⟨pointer, size, fun i inside => rawBodyWritten start.place ?_⟩
      rwa [rawBytesLength ready.inputFits] at inside
  · let encoded := inputPart start.place offset width
    let slack := start.place.length - produced
    have length := inputPartLength ready.inputFits
    have add : produced + slack = start.place.length := by
      have := ready.outputFits
      dsimp [slack]
      omega
    have finite : start.place.length < 2 ^ 64 := by
      have range := s.regs.r13.isLt
      rwa [ready.values.target] at range
    have cap := ready.capacity
    have spans : 24 + produced + slack ≤ start.place.capacity := by omega
    have descriptor : CompressedReady start s offset encoded produced slack := by
      refine ⟨⟨ready.pc, ready.live, ready.direction, ready.cells, ready.values.stack, ready.source,
        ?_, ?_, fun _ _ selected => inputPartValues selected⟩,
        ready.values.producedWord, ?_, ready.values.output, ?_, outputPartContains entry spans⟩
      · rw [show encoded.length = width from length, ready.length]
      · rw [show encoded.length = width from length]
        exact ready.inputFits
      · rw [add]
        exact ready.values.targetWord
      · rwa [add]
    obtain ⟨_, actual, _, _, _, scheduled, scope⟩ := replayCompressedDetailed entry descriptor
    have deterministic := dataPayloadPublic entry entry rfl plan
      (show DataPayloadSchedule start true offset width produced actual from scheduled)
    subst trace
    refine ⟨scope, ?_⟩
    intro bytes ok
    change compressedPayload slack encoded = .ok bytes at ok
    have header (slot : Nat) (fits : 24 ≤ slot ∧ slot + 8 ≤ 40) :
        LocalWordWritten start.place slot actual := by
      intro a lane
      apply compressedChecksumDescriptorWritten entry scheduled ok
      have memory := localOwned entry (offset := 24) (width := 16) (by decide) (by decide)
      have desc := entry.mutableValid (region := start.place.scratch) (by simp [Placement.mutable])
      have valid := Snappy.GetUncompressedLength.X86_64.validSubregion (inner := localSlot start.place 24 16) desc memory
      have inside := Snappy.ReadLength.X86_64.containsOffset valid (offset := slot - 24) (width := 8)
        (by change slot - 24 + 8 ≤ 16; omega) (by decide)
      have identity : (localSlot start.place 24 16).base + BitVec.ofNat 64 (slot - 24) =
          start.place.frameStart + BitVec.ofNat 64 slot := by
        unfold localSlot
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 + (slot - 24) = slot by omega]
      obtain ⟨i, bound, rfl⟩ := lane
      rw [identity] at inside
      exact laneInRegion valid inside bound
    exact ⟨header 24 (by decide), header 32 (by decide), compressedOutputWritten entry scheduled ok⟩

end Snappy.FrameUncompress.X86_64
