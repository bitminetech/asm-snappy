import SnappyProofs.FrameUncompress.ARM64HeaderPhase
import SnappyProofs.FrameUncompress.ARM64Ownership

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyReference
open EthLib.Networking.Snappy
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

def nextBody (need : Nat) (tag : UInt8) (size : Nat) (rest : List UInt8) : Except Refusal Snappy.FrameUncompress.Chunk :=
  let body := rest.take size
  (readDataLength tag body).bind (fun length =>
    if maxChunkLength < length then .error .chunkLength
    else if need < length then .error .tooLong
    else ((decodeChunk tag body).mapError frameRefusal).map
      (fun decoded => ⟨length, decoded, 4 + size, rest.drop size⟩))

@[local simp] private theorem throwFrameRefusal {α : Type} (why : Refusal) :
    (throw why : Except Refusal α) = .error why := rfl

private theorem headerMatchesBody (need : Nat) (first : Bool) (tag low middle high : UInt8) (rest : List UInt8) :
    nextChunk need first (tag :: low :: middle :: high :: rest) =
      let size := EthLib.Base.ByteOrder.ofLE #v[low, middle, high]
      match chunkHeaderRefusal first tag rest.length size with
      | none => nextBody need tag size rest
      | some reason => .error reason := by
  let size := EthLib.Base.ByteOrder.ofLE #v[low, middle, high]
  have typeConstant : streamIdentifierType = 255 := rfl
  by_cases missing : (first && tag != 255) = true
  · simp [nextChunk, chunkHeaderRefusal, typeConstant, missing, bind, Except.bind]
  · by_cases reserved : 2 ≤ tag.toNat ∧ tag.toNat < 128
    · have kind : (2 : UInt8) ≤ tag ∧ tag < (128 : UInt8) := reserved
      simp [nextChunk, chunkHeaderRefusal, typeConstant, missing, reserved, kind, bind, Except.bind]
    · have kind : ¬((2 : UInt8) ≤ tag ∧ tag < (128 : UInt8)) := reserved
      by_cases short : rest.length < size
      · simp [nextChunk, chunkHeaderRefusal, typeConstant, missing, reserved, kind, short, size, bind, Except.bind]
      · simp [nextChunk, chunkHeaderRefusal, typeConstant, missing, reserved, kind, short, size, nextBody,
          bind, Except.bind, pure, Except.pure, Except.map]


def BodyPost (origin : Invocation) (final : State) (used : Nat) (out : ByteArray)
    (size count : Nat) : Except Refusal Snappy.FrameUncompress.Chunk → Prop
  | .error reason =>
    count ≤ 200 + periodCost origin * size + 14 * LoopNeed origin out ∧ LoopFailure origin final reason
  | .ok chunk =>
    count ≤ 200 + periodCost origin * size + 14 * chunk.length ∧
    (⟨chunk.decoded.toArray⟩ : ByteArray).size = chunk.length ∧
    chunk.tail = remainingBytes origin (used + chunk.consumed) ∧ chunk.consumed = 4 + size ∧
    LoopReady origin final (used + chunk.consumed) (out ++ ⟨chunk.decoded.toArray⟩)

abbrev BodyObserver := Nat → ByteArray → UInt8 → Nat → List UInt8 → List Access → Prop

def BodyStep (origin : Invocation) (schedule : BodyObserver) : Prop :=
  ∀ (s : State) (used : Nat) (out : ByteArray) (tag : UInt8) (size : Nat) (rest : List UInt8),
    CheckedHeader origin s used out tag size → out.size < origin.length →
    rest = (remainingBytes origin used).drop 4 →
    ∃ final count trace, ActualPath origin count trace s final ∧ (∀ earlier, Owned origin earlier trace) ∧
      schedule used out tag size rest trace ∧
      BodyPost origin final used out size count (nextBody (LoopNeed origin out) tag size rest)

def chunkHeaderTrace (origin : Invocation) (used : Nat) (tag : UInt8) : List Access :=
  sequentialFetch origin.code [22, 23, 24, 25, 26] ++
    (headerReadTrace origin.code (origin.data + BitVec.ofNat 64 used) ++
      headerDispatchTrace origin.code (decide (used = 0)) tag)

def ChunkSchedule (origin : Invocation) (body : BodyObserver) (used : Nat) (out : ByteArray) (trace : List Access) : Prop :=
  match remainingBytes origin used with
  | tag :: low :: middle :: high :: rest =>
    let extent := EthLib.Base.ByteOrder.ofLE #v[low, middle, high]
    let head := chunkHeaderTrace origin used tag
    match chunkHeaderRefusal (decide (used = 0)) tag rest.length extent with
    | some _ => trace = head
    | none => ∃ tail, body used out tag extent rest tail ∧ trace = head ++ tail
  | _ => trace = sequentialFetch origin.code [22, 23, 24, 25, 26]

private theorem shorterThanHeader {bytes : List UInt8} (few : bytes.length < 4) (need : Nat) (first : Bool) :
    nextChunk need first bytes = .error .truncated := by
  match bytes with
  | [] | [_] | [_, _] | [_, _, _] => rfl
  | _ :: _ :: _ :: _ :: tail =>
    simp only [List.length_cons] at few
    omega

private theorem headerIn {bytes : List UInt8} (enough : 4 ≤ bytes.length) :
    ∃ tag low middle high rest, bytes = tag :: low :: middle :: high :: rest := by
  match bytes with
  | [] | [_] | [_, _] | [_, _, _] =>
    simp only [List.length_nil, List.length_cons] at enough
    omega
  | tag :: low :: middle :: high :: rest => exact ⟨tag, low, middle, high, rest, rfl⟩

theorem assembleChunkStep {origin : Invocation} {schedule : BodyObserver} (entry : Entry origin)
    (body : BodyStep origin schedule) : ChunkStep origin (ChunkSchedule origin schedule) := by
  intro s used out ready need
  by_cases fits : 4 ≤ (remainingBytes origin used).length
  · obtain ⟨tag, low, middle, high, rest, shape⟩ := headerIn fits
    let extent := EthLib.Base.ByteOrder.ofLE #v[low, middle, high]
    obtain ⟨head, n, trace, advanced, headBound, headOwned, headTrace, answer⟩ := readListedHeader entry ready need shape
    change (match chunkHeaderRefusal (decide (used = 0)) tag rest.length extent with
      | none => CheckedHeader origin head used out tag extent
      | some reason => LoopFailure origin head reason) at answer
    rw [shape, headerMatchesBody]
    dsimp only
    cases route : chunkHeaderRefusal (decide (used = 0)) tag rest.length extent with
    | some why =>
      rw [route] at answer
      have failed : LoopFailure origin head why := answer
      have scheduled : ChunkSchedule origin schedule used out trace := by
        rw [ChunkSchedule, shape]
        dsimp only
        rw [route]
        exact headTrace
      exact ⟨head, n, trace, advanced, headOwned, scheduled, ⟨by
        have positive : 700 ≤ periodCost origin := by unfold periodCost; omega
        have source := Nat.mul_le_mul_left (periodCost origin) fits
        change periodCost origin * 4 ≤ periodCost origin * LoopSourceSize origin used at source
        omega, failed⟩⟩
    | none =>
      rw [route] at answer
      have accepted : CheckedHeader origin head used out tag extent := answer
      have suffix : rest = (remainingBytes origin used).drop 4 := by rw [shape]; rfl
      obtain ⟨after, count, accesses, processed, owned, observed, result⟩ := body head used out tag extent rest accepted need suffix
      have scheduled : ChunkSchedule origin schedule used out (trace ++ accesses) := by
        rw [ChunkSchedule, shape]
        dsimp only
        rw [route]
        exact ⟨accesses, observed, by rw [headTrace] <;> rfl⟩
      have room : extent + 4 ≤ LoopSourceSize origin used := by
        rw [LoopSourceSize, remainingBytesSize]
        have := accepted.fits
        omega
      have rate : 700 ≤ periodCost origin := by unfold periodCost; omega
      cases output : nextBody (LoopNeed origin out) tag extent rest with
      | error why =>
        rw [output] at result
        change (_ ≤ 200 + periodCost origin * extent + 14 * LoopNeed origin out) ∧ _ at result
        refine ⟨after, n + count, trace ++ accesses, advanced.append processed,
          (fun earlier => (headOwned earlier).join (owned _)), scheduled, ?_⟩
        have cost := Nat.mul_le_mul_left (periodCost origin) room
        rw [Nat.mul_add] at cost
        exact ⟨by omega, result.2⟩
      | ok next =>
        rw [output] at result
        obtain ⟨time, bytes, tail, readCount, loop⟩ := result
        refine ⟨after, n + count, trace ++ accesses, advanced.append processed,
          (fun earlier => (headOwned earlier).join (owned _)), scheduled, ?_⟩
        refine ⟨?_, bytes, tail, loop⟩
        rw [readCount, Nat.mul_add]
        omega
  · have few : (remainingBytes origin used).length < 4 := by omega
    rw [shorterThanHeader few]
    have short : origin.bytes.size - used < 4 := by rwa [remainingBytesSize] at few
    obtain ⟨rows, checked, count, pc, sites⟩ := loopHeaderGate ready need
    obtain ⟨replay, owned⟩ := stepsOnly entry checked sites (by decide +kernel)
    let final := headerChecked origin.code s
    have stop : final.pc = refusalAddress origin.code .truncated := by
      change final.pc = origin.code + 536#64
      simpa only [short, ite_true] using pc
    have inherited := ready.readOnly (after := final) rfl rfl rfl rfl (headerCheckedRegisters origin.code s)
    have f := inherited.frame
    have frame : FrameReady origin final := ⟨f.image, f.running, f.saved, f.frame, f.aligned, f.readable, f.vectors⟩
    have shortSchedule : ChunkSchedule origin schedule used out (sequentialFetch origin.code [22, 23, 24, 25, 26]) := by
      unfold ChunkSchedule
      generalize remainingBytes origin used = input at few ⊢
      match input with
      | [] | [_] | [_,_] | [_,_,_] => rfl
      | _ :: _ :: _ :: _ :: rest => simp only [List.length_cons] at few; omega
    exact ⟨final, _, _, replay, owned, shortSchedule, by omega,
      ⟨frame, inherited.memory, stop, by decide, inherited.capacity⟩⟩

theorem chunkSchedulePublic {l r : Invocation} {leftBody rightBody : BodyObserver}
    (same : PublicEq l r)
    (compare : ∀ used out tag size rest first second,
      leftBody used out tag size rest first → rightBody used out tag size rest second → first = second)
    (used : Nat) (out : ByteArray) {first second : List Access}
    (a : ChunkSchedule l leftBody used out first) (b : ChunkSchedule r rightBody used out second) : first = second := by
  unfold ChunkSchedule at a b
  have source : remainingBytes l used = remainingBytes r used := by simp only [remainingBytes, same.stream]
  rw [source] at a
  match input : remainingBytes r used with
  | [] | [_] | [_,_] | [_,_,_] =>
    rw [input] at a b
    have left : first = sequentialFetch l.code [22, 23, 24, 25, 26] := a
    have right : second = sequentialFetch r.code [22, 23, 24, 25, 26] := b
    rw [left, right, same.code]
  | tag :: low :: middle :: high :: remaining =>
    rw [input] at a b
    dsimp only at a b
    have header : chunkHeaderTrace l used tag = chunkHeaderTrace r used tag := by
      simp only [chunkHeaderTrace, same.code, same.data]
    cases route : chunkHeaderRefusal (decide (used = 0)) tag remaining.length (EthLib.Base.ByteOrder.ofLE #v[low, middle, high]) with
    | some reason =>
      rw [route] at a b
      exact a.trans (header.trans b.symm)
    | none =>
      rw [route] at a b
      obtain ⟨tailA, bodyA, rfl⟩ := a
      obtain ⟨tailB, bodyB, rfl⟩ := b
      rw [header, compare _ _ _ _ _ _ _ bodyA bodyB]

end Snappy.FrameUncompress.ARM64
