import SnappyProofs.FrameUncompress.X86_64ChunkReference
import SnappyProofs.FrameUncompress.X86_64LoopGate
import SnappyProofs.FrameUncompress.X86_64IterationPublic
import SnappyProofs.FrameUncompress.X86_64IterationScopes

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)
open EthLib.Base.ByteOrder (ofLE)

def IterationPost (start : Invocation) (s : Cpu) (used : Nat) (out : ByteArray) (ticks : Nat) :
    Except SnappyReference.Refusal Chunk → Prop
  | .error why => ticks ≤ 40 + 780 * (remaining start.place.bytes used).length + 19 * (start.place.length - out.size) ∧
      FinishState start s ∧ FinishState.result start s (.error why)
  | .ok packet => ticks ≤ 780 * packet.consumed + 19 * packet.length ∧
      (⟨packet.decoded.toArray⟩ : ByteArray).size = packet.length ∧
      packet.tail = remaining start.place.bytes (used + packet.consumed) ∧
      LoopCursor start s (used + packet.consumed) (out ++ ⟨packet.decoded.toArray⟩)

private theorem envelopeBudget (start : Invocation) (used width : Nat) (tag : UInt8) :
    (envelopeEvents start used width tag).length ≤ 21 := by
  unfold envelopeEvents headerEvents firstTagTrace reservedEvents boundsEvents dispatchEvents
  repeat' split
  all_goals simp

private theorem envelopeRefused {p : Placement} {used width : Nat} {tag : UInt8} {why : Refusal}
    (failure : envelopeRefusal p used width tag = some why) :
    envelopeTarget p used width tag = p.code + BitVec.ofNat 64 why.offset := by
  unfold envelopeRefusal at failure
  by_cases id : missingIdentifier used tag
  · have r : Refusal.identifier = why := Option.some.inj (by simpa [id] using failure)
    subst why
    simp [envelopeTarget, id, Refusal.offset]
  by_cases reserved : reservedTag tag
  · have r : Refusal.unskippable = why := Option.some.inj (by simpa [id, reserved] using failure)
    subst why
    simp [envelopeTarget, id, reserved, Refusal.offset]
  by_cases past : p.bytes.size < used + 4 + width
  · have r : Refusal.shortInput = why := Option.some.inj (by simpa [id, reserved, past] using failure)
    subst why
    simp [envelopeTarget, id, reserved, past, Refusal.offset]
  · simp [id, reserved, past] at failure

private theorem envelopeAccepted {p : Placement} {used width : Nat} {tag : UInt8}
    (none : envelopeRefusal p used width tag = none) :
    ¬missingIdentifier used tag ∧ ¬reservedTag tag ∧ used + 4 + width ≤ p.bytes.size := by
  unfold envelopeRefusal at none
  split at none
  · contradiction
  rename_i id
  split at none
  · contradiction
  rename_i reserved
  split at none
  · contradiction
  rename_i past
  exact ⟨id, reserved, Nat.le_of_not_gt past⟩

set_option maxRecDepth 27000 in
set_option maxHeartbeats 18000000 in
private theorem acceptedBody {start : Invocation} (entry : Entry start) {s before origin : Cpu}
    {used : Nat} {out : ByteArray} {tag low middle high : UInt8} {rest : List UInt8}
    (shape : remaining start.place.bytes used = tag :: low :: middle :: high :: rest)
    (envelope : EnvelopeResult start before s used (ofLE #v[low, middle, high]) tag)
    (opened : envelopeRefusal start.place used (ofLE #v[low, middle, high]) tag = none)
    (loop : LoopCursor start origin used out) (regs : CursorValues start s used out.size)
    (protectedMemory : LoopMemory start s.mem out) (direction : s.flags.df = false) :
    ∃ final trace, Path start.place.code trace s final ∧
      AfterEnvelopeSchedule start used (ofLE #v[low, middle, high]) tag out trace ∧
      (∀ past, LocalWordWritten start.place 56 past → OwnsRows start.place past trace) ∧
      match ethlibPacket (start.place.length - out.size) tag (ofLE #v[low, middle, high]) rest with
      | .error why => trace.length ≤ 260 + 560 * ofLE #v[low, middle, high] + 10 * (start.place.length - out.size) ∧
          FinishState start final ∧ FinishState.result start final (.error why)
      | .ok packet => trace.length ≤ 260 + 560 * ofLE #v[low, middle, high] + 10 * packet.length ∧
          (⟨packet.decoded.toArray⟩ : ByteArray).size = packet.length ∧
          packet.tail = remaining start.place.bytes (used + packet.consumed) ∧
          packet.consumed = 4 + ofLE #v[low, middle, high] ∧
          LoopCursor start final (used + packet.consumed) (out ++ ⟨packet.decoded.toArray⟩) := by
  let width := ofLE #v[low, middle, high]
  let need := start.place.length - out.size
  have openedAt : envelopeRefusal start.place used width tag = none := opened
  obtain ⟨id, reserved, fits⟩ := envelopeAccepted opened
  have past : ¬start.place.bytes.size < used + 4 + width := Nat.not_lt_of_ge fits
  have payload := envelope.pointer id reserved fits
  have position : s.rip = dispatchTarget start.place tag := by
    simpa [envelopeTarget, id, reserved, past, width] using envelope.pc
  have extent : s.regs.rax.toNat = width := by
    have small := EthLib.Base.ByteOrder.ofLE_lt #v[low, middle, high]
    have finite : width < 2 ^ 64 := by
      change width < 256 ^ 3 at small
      omega
    rw [envelope.widthReg, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt finite
  by_cases data : tag.toNat ≤ 1
  · have atData : s.rip = start.place.code + 178#64 := by
      rw [position]
      simp [dispatchTarget, show tag.toNat ≠ 255 by omega, show ¬1 < tag.toNat by omega]
    obtain ⟨checked, head, live, unchangedRegs, unchangedMem, checkedPC⟩ :=
      replayDataGate entry .checksumWidth atData envelope.live envelope.cells
    have queued := regs.keep (SameCursor.regs unchangedRegs)
    have cells : LoopMemory start checked.mem out := unchangedMem.symm ▸ protectedMemory
    have test : DataGate.checksumWidth.rejects s ↔ width < 4 := by
      change s.regs.rax.toNat < 4 ↔ _
      rw [extent]
    have pathHead : (DataGate.checksumWidth.events start.place).length = 2 := rfl
    by_cases short : width < 4
    · rw [shortDataPacket (bodyAfterHeader shape) data short fits]
      have stopped : checked.rip = start.place.code + 526#64 := by
        rw [checkedPC, ite_eq_left (test.mpr short)]
        rfl
      obtain ⟨final, path, finish, error⟩ := finishRefusal entry .chunkLength stopped live queued.stack cells
      refine ⟨final, _, head.append path, ?_, ?_, ?_, finish, error⟩
      · change AfterEnvelopeSchedule start used width tag out _
        simp only [AfterEnvelopeSchedule, openedAt, data, short, ite_true]
      · intro past _
        exact (dataGateScope entry _ .checksumWidth).append (refusalScope entry _ .chunkLength)
      · simp only [List.length_append, pathHead]
        have n : (refusalEvents start.place.code .chunkLength).length = 2 := rfl
        omega
    have atBody : checked.rip = start.place.code + 188#64 := by
      rw [checkedPC, ite_eq_right (fun h => short (test.mp h))]
      rfl
    rw [dataPacketResult (bodyAfterHeader shape) data (by omega) fits]
    have op : DataStartReady start checked (used + 4) width used out tag :=
      ⟨atBody, live, head.direction.trans direction, queued, cells, by rw [unchangedRegs]; exact envelope.tagReg,
        by rw [unchangedRegs]; exact extent, by rw [unchangedRegs]; exact payload, by omega, fits, loop.outputBound, loop.capacity⟩
    have headerWord : checked.mem.readSize .q (start.place.frameStart + 56#64) = BitVec.ofNat 64 width := by
      rw [unchangedMem, envelope.widthWord]
    obtain ⟨final, trace, bodyPath, schedule, bodyScope, answer⟩ := replayDataChunk entry ⟨op, headerWord⟩
    have plan : AfterEnvelopeSchedule start used width tag out (DataGate.checksumWidth.events start.place ++ trace) := by
      simp only [AfterEnvelopeSchedule, openedAt, data, short, ite_true, ite_false]
      exact ⟨trace, schedule, rfl⟩
    have ownership (past : List (List Access)) (written : LocalWordWritten start.place 56 past) :
        OwnsRows start.place past (DataGate.checksumWidth.events start.place ++ trace) :=
      (dataGateScope entry _ .checksumWidth).append (bodyScope _ (written.extend _))
    cases body : dataResult start.place (decide (tag.toNat = 0)) (used + 4) width need with
    | error e =>
      change (match dataResult start.place (decide (tag.toNat = 0)) (used + 4) width need with
        | .ok bytes => _ | .error why => _) at answer
      rw [body] at answer
      simp only [Except.map]
      refine ⟨final, _, head.append bodyPath, plan, ownership, ?_, answer.2⟩
      simp only [List.length_append, pathHead]
      have := answer.1
      omega
    | ok bytes =>
      change (match dataResult start.place (decide (tag.toNat = 0)) (used + 4) width need with
        | .ok bytes => _ | .error why => _) at answer
      rw [body] at answer
      simp only [Except.map]
      have bytesEq : (⟨bytes.data.toList.toArray⟩ : ByteArray) = bytes := by cases bytes; simp
      refine ⟨final, _, head.append bodyPath, plan, ownership, ?_, by trivial, bodyTail shape, by trivial, ?_⟩
      · simp only [List.length_append, pathHead]
        have := answer.1
        omega
      · rw [bytesEq, ← Nat.add_assoc]
        exact answer.2
  · have skip : s.rip = start.place.code + (if tag.toNat = 255 then 438#64 else 460#64) := by
      rw [position, dispatchTarget]
      by_cases id : tag.toNat = 255 <;> simp [id, show 1 < tag.toNat by omega]
    rw [nonDataPacket (bodyAfterHeader shape) (by omega) reserved]
    obtain ⟨final, trace, replay, schedule, budget, answer⟩ := replayNonData entry
      ⟨skip, envelope.live, regs, protectedMemory, extent, envelope.widthWord, payload, fits, loop.outputBound, loop.capacity⟩
    have plan : AfterEnvelopeSchedule start used width tag out trace := by
      simpa only [AfterEnvelopeSchedule, openedAt, data, ite_false] using schedule
    have ownership (past : List (List Access)) (written : LocalWordWritten start.place 56 past) :
        OwnsRows start.place past trace := nonDataScope entry past written fits schedule
    cases choice : nonDataResult start.place tag used width with
    | error why =>
      rw [choice] at answer
      simp only [Except.mapError, Except.map]
      exact ⟨final, trace, replay, plan, ownership, by omega, answer⟩
    | ok ignored =>
      rw [choice] at answer
      simp only [Except.mapError, Except.map]
      refine ⟨final, trace, replay, plan, ownership, by omega, by trivial, bodyTail shape, by trivial, ?_⟩
      have empty : (⟨([] : List UInt8).toArray⟩ : ByteArray) = ByteArray.empty := rfl
      rw [empty, ByteArray.append_empty, ← Nat.add_assoc]
      exact answer

set_option maxRecDepth 27000 in
set_option maxHeartbeats 18000000 in
theorem replayChunk {start : Invocation} (entry : Entry start) {s : Cpu} {used : Nat} {out : ByteArray}
    (loop : LoopCursor start s used out) (direction : s.flags.df = false) (pending : out.size < start.place.length) :
    ∃ final trace, Path start.place.code trace s final ∧ IterationSchedule start used out trace ∧
      (∀ past, OwnsRows start.place past trace) ∧
      IterationPost start final used out trace.length
        (nextChunk (start.place.length - out.size) (decide (used = 0)) (remaining start.place.bytes used)) := by
  obtain ⟨a, gate, live⟩ := replayLoopHead entry loop pending
  have gateTicks : (gateTrace start.place out.size).length = 6 := by
    simp [gateTrace, show out.size ≠ start.place.length from Nat.ne_of_lt pending]
  have sizeRemain := remainingSize start.place.bytes used
  by_cases short : start.place.bytes.size < used + 4
  · have few : (remaining start.place.bytes used).length < 4 := by omega
    rw [shortHeaderList few]
    have atRefusal : a.rip = start.place.code + 540#64 := by
      have pc := live.route
      rwa [ite_eq_left short] at pc
    obtain ⟨final, rejected, status, value⟩ := finishRefusal entry .shortInput atRefusal live.live live.cursor.stack live.memory
    refine ⟨final, _, gate.append rejected, ?_, ?_, ?_, status, value⟩
    · simp only [IterationSchedule, short, ite_true]
    · intro past
      exact (gateScope entry past out.size).append (refusalScope entry _ .shortInput)
    · change (gateTrace start.place out.size ++ refusalEvents start.place.code .shortInput).length ≤ _
      rw [List.length_append, gateTicks]
      have refuses : (refusalEvents start.place.code .shortInput).length = 2 := rfl
      omega
  have enough : 4 ≤ (remaining start.place.bytes used).length := by omega
  obtain ⟨tag, lo, mid, hi, rest, shape⟩ := fullHeaderList enough
  let width := ofLE #v[lo, mid, hi]
  have atHeader : HeaderAt start a used := by
    have atBody := live.route
    rwa [ite_eq_right short] at atBody
  obtain ⟨b, rows, after⟩ := replayEnvelope entry atHeader live.cursor shape
  have registers := live.cursor.keep after.cursor
  have fit : 24 + out.size ≤ start.place.capacity := by
    have := loop.capacity
    have := loop.outputBound
    omega
  have owns : LoopMemory.Stability start.place a.mem b.mem out := by
    rw [after.memory]
    exact LoopMemory.Stability.localWrite entry fit (offset := 56) (Or.inr ⟨by decide, by decide⟩) _
  have memory := live.memory.retain entry after.cells fit owns
  have head := gate.append rows
  have inputHeaderFits : used + 4 ≤ start.place.bytes.size := Nat.le_of_not_gt short
  have frontScope (past : List (List Access)) :
      OwnsRows start.place past (gateTrace start.place out.size ++ envelopeEvents start used width tag) :=
    (gateScope entry past out.size).append (envelopeScope entry _ inputHeaderFits)
  have rowTicks := envelopeBudget start used width tag
  rw [packetByHeader _ shape]
  change ∃ final trace, Path start.place.code trace s final ∧ IterationSchedule start used out trace ∧
    (∀ past, OwnsRows start.place past trace) ∧
    IterationPost start final used out trace.length (match envelopeRefusal start.place used width tag with
      | none => ethlibPacket (start.place.length - out.size) tag width rest
      | some why => .error why.reason)
  cases decision : envelopeRefusal start.place used width tag with
  | some why =>
    have rejected := after.pc.trans (envelopeRefused decision)
    obtain ⟨final, tail, state, error⟩ := finishRefusal entry why rejected after.live registers.stack memory
    refine ⟨final, _, head.append tail, ?_, ?_, ?_, state, error⟩
    · simp only [IterationSchedule, short, ite_false, shape]
      refine ⟨_, ?_, rfl⟩
      change AfterEnvelopeSchedule start used width tag out _
      simp only [AfterEnvelopeSchedule, decision]
    · intro past
      exact (frontScope past).append (refusalScope entry _ why)
    · change ((gateTrace start.place out.size ++ envelopeEvents start used width tag) ++
        refusalEvents start.place.code why).length ≤ _
      rw [List.length_append, List.length_append, gateTicks]
      have refuseTicks : (refusalEvents start.place.code why).length ≤ 2 := by
        cases why <;> simp [refusalEvents, Refusal.offset]
      omega
  | none =>
    obtain ⟨final, trace, nativeBody, plan, bodyScope, result⟩ :=
      acceptedBody entry shape after decision loop registers memory (head.direction.trans direction)
    have bounded := (envelopeAccepted decision).2.2
    have available : 4 + width ≤ (remaining start.place.bytes used).length := by
      rw [remainingSize]
      omega
    let nativeTicks := (gateTrace start.place out.size ++ envelopeEvents start used width tag ++ trace).length
    have extend : nativeTicks ≤ 27 + trace.length := by
      dsimp [nativeTicks]
      rw [List.length_append, List.length_append, gateTicks]
      omega
    refine ⟨final, _, head.append nativeBody, ?_, ?_, ?_⟩
    · simp only [IterationSchedule, short, ite_false, shape]
      exact ⟨trace, plan, rfl⟩
    · intro past
      have written := envelopeWidthWritten start used width tag
      have lifted : LocalWordWritten start.place 56
          ((past ++ gateTrace start.place out.size) ++ envelopeEvents start used width tag) :=
        fun address covered => (written address covered).after
      exact (frontScope past).append (bodyScope _ (by simpa only [List.append_assoc] using lifted))
    change IterationPost start final used out nativeTicks (ethlibPacket (start.place.length - out.size) tag width rest)
    cases body : ethlibPacket (start.place.length - out.size) tag width rest with
    | error why =>
      change (match ethlibPacket (start.place.length - out.size) tag width rest with
        | .error why => _ | .ok packet => _) at result
      rw [body] at result
      refine ⟨?_, result.2⟩
      have time := result.1
      have total := Nat.mul_le_mul_left 780 available
      rw [Nat.mul_add] at total
      omega
    | ok packet =>
      change (match ethlibPacket (start.place.length - out.size) tag width rest with
        | .error why => _ | .ok packet => _) at result
      rw [body] at result
      obtain ⟨bodyCost, exactSize, remainingTail, consumed, state⟩ := result
      refine ⟨?_, exactSize, remainingTail, state⟩
      rw [consumed, Nat.mul_add]
      omega

end Snappy.FrameUncompress.X86_64
