import SnappyProofs.FrameUncompress.ARM64FinishSuccess

namespace Snappy.FrameUncompress.ARM64

open Arm64
open SnappyReference
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 23000
set_option maxHeartbeats 6500000

structure Executed (origin finish : Invocation) (count : Nat) (trace : List Access) : Prop where
  run : Runs origin finish count trace
  bound : count ≤ expected.bound origin
  reference : ReferenceAt origin finish.cpu
  abi : ABI origin finish
  memory : MemoryFrame origin finish.cpu.mem
  owned : Owned origin [] trace

def completionTrace (origin : Invocation) : Except Refusal (ByteArray × Nat) → List Access
  | .error why => sequentialFetch origin.code (refusalSites why) ++ localTrace origin.code (frameRegion origin).base returnSchedule
  | .ok _ => publicationTrace origin.code origin.output origin.consumed ++ localTrace origin.code (frameRegion origin).base returnSchedule

def CallSchedule (origin : Invocation) (observeChunk : ChunkObserver) (trace : List Access) : Prop :=
  if origin.capacity < 24 + origin.length then
    trace = capacityEntryTrace origin ++ completionTrace origin (.error .bufferTooSmall)
  else ∃ bodyTrace, LoopSchedule origin observeChunk origin.bytes.size 0 ByteArray.empty bodyTrace ∧
    trace = (capacityEntryTrace origin ++ sequentialFetch origin.code [18, 19, 20, 21]) ++
      (bodyTrace ++ completionTrace origin (frameUncompress origin.bytes origin.length origin.capacity))

private theorem initialReference {s : Invocation} (room : 24 + s.length ≤ s.capacity) :
    frameUncompress s.bytes s.length s.capacity =
      readFrameChunks (LoopNeed s ByteArray.empty) (decide ((0 : Nat) = 0)) (remainingBytes s 0)
        ByteArray.empty 0 s.bytes.size := by
  have fits : ¬s.capacity < 24 + s.length := by omega
  simp [frameUncompress, byteListHeaderSize, fits, remainingBytes, LoopNeed]

private theorem initialFuel (s : Invocation) : LoopSourceSize s 0 ≤ s.bytes.size := by
  unfold LoopSourceSize
  rw [remainingBytesSize, Nat.sub_zero]
  exact Nat.le_refl _

private theorem smallCapacityRun {s : Invocation} (entry : Entry s) (short : s.capacity < 24 + s.length)
    (observeChunk : ChunkObserver) : ∃ finish count trace, Executed s finish count trace ∧ CallSchedule s observeChunk trace := by
  obtain ⟨n, trace, path, initialSize, prefixOwned, prefixTrace, branch⟩ := enteredCapacityPath entry
  have atRefusal : (afterCapacity s).pc = refusalAddress s.code .bufferTooSmall := by
    change (afterCapacity s).pc = s.code + 496#64
    rwa [ite_eq_left short] at branch
  obtain ⟨finish, k, more, returned, bound, abi, running, link, memory, status, refuses, refusalTrace⟩ :=
    nativeRefusal (s := afterCapacity s) entry (capacityReady entry) .bufferTooSmall (by decide) atRefusal
  have preserved : finish.mem = (prologue s.cpu).mem := memory.trans (capacityMemory s)
  have frame : MemoryFrame s finish.mem := by
    rw [preserved]
    exact enteredMemoryFrame entry
  have original : finish.mem.read64 s.output = s.cpu.mem.read64 s.output := by
    rw [preserved]
    have separate := entry.mutableSeparate
    change [frameRegion s, outputRegion s, consumedRegion s].Pairwise _ at separate
    have apart : (frameRegion s).disjoint (outputRegion s) :=
      (List.pairwise_cons.mp separate).1 (outputRegion s) (by simp)
    have valid := entry.valid (outputRegion s) (by simp [mutableRegions])
    have fits : 0 + 8 ≤ (outputRegion s).size := by change 8 ≤ max 8 s.capacity; omega
    have same := initialWordStable entry apart valid fits
    change (prologue s.cpu).mem.read64 (s.output + 0#64) = s.cpu.mem.read64 (s.output + 0#64) at same
    simpa only [BitVec.add_zero] using same
  let final : Invocation := { s with cpu := finish }
  have exec : Runs s final (n + k) (trace ++ more) := ⟨rfl, running, link, path.append returned⟩
  have ref : ReferenceAt s finish := by
    refine ⟨original, ?_⟩
    simpa only [frameUncompress, byteListHeaderSize, short, ite_true] using status
  have budget : n + k ≤ expected.bound s := by
    change n + k ≤ 64 + (6 * s.length + 700) * s.bytes.size + 14 * s.length
    omega
  refine ⟨final, n + k, trace ++ more, ⟨exec, budget, ref, abi, frame,
    (prefixOwned []).join (by simpa only [List.nil_append] using refuses trace)⟩, ?_⟩
  rw [CallSchedule, ite_eq_left short, prefixTrace, refusalTrace] <;> rfl

theorem executeFramedCall {s : Invocation} {observeChunk : ChunkObserver} (entry : Entry s) (stepChunk : ChunkStep s observeChunk) :
    ∃ finish count trace, Executed s finish count trace ∧ CallSchedule s observeChunk trace := by
  by_cases short : s.capacity < 24 + s.length
  · exact smallCapacityRun entry short observeChunk
  have room : 24 + s.length ≤ s.capacity := by omega
  obtain ⟨n, trace, begin, startSize, beginOwned, beginTrace, ready⟩ := beginChunkLoop entry room
  obtain ⟨middle, count, bodyTrace, loop, ownsBody, bodySchedule, bound, result⟩ := executeLoop entry stepChunk s.bytes.size ready (initialFuel s)
  rw [← initialReference room] at result
  have original := begin.append loop
  have budget : count ≤ 10 + periodCost s * s.bytes.size + 14 * s.length := by
    have source : LoopSourceSize s 0 = s.bytes.size := by
      unfold LoopSourceSize
      rw [remainingBytesSize, Nat.sub_zero]
    rw [source] at bound
    simpa [LoopNeed] using bound
  cases reference : frameUncompress s.bytes s.length s.capacity with
  | error why =>
    rw [reference] at result
    change LoopFailure s middle why at result
    obtain ⟨finish, k, more, returned, limit, abi, running, link, memory, status, endOwned, endTrace⟩ :=
      nativeRefusal entry result.frame why result.valid result.refusal
    refine ⟨_, n + count + k, _, ⟨⟨rfl, running, link, original.append returned⟩, ?_, ?_, abi,
      memory.symm ▸ result.memory, ((beginOwned []).join (by simpa only [List.nil_append] using ownsBody trace)).join
        (by simpa only [List.nil_append] using endOwned (trace ++ bodyTrace))⟩, ?_⟩
    · change n + count + k ≤ 64 + periodCost s * s.bytes.size + 14 * s.length
      omega
    · refine ⟨?_, ?_⟩
      · rw [memory]; exact result.capacity
      · rw [reference]; exact status
    · rw [CallSchedule, ite_eq_right short]
      exact ⟨bodyTrace, bodySchedule, by rw [beginTrace, endTrace, reference, List.append_assoc] <;> rfl⟩
  | ok resultData =>
    obtain ⟨output, consumed⟩ := resultData
    rw [reference] at result
    change LoopSuccess s middle output consumed at result
    obtain ⟨finish, tail, returned, abi, running, link, frame, status, capacity, consumed, offset, size, bytes, endOwned, endTrace⟩ :=
      nativeSuccess entry result room
    refine ⟨_, n + count + 12, _, ⟨⟨rfl, running, link, original.append returned⟩, ?_, ?_, abi, frame,
      ((beginOwned []).join (by simpa only [List.nil_append] using ownsBody trace)).join
        (by simpa only [List.nil_append] using endOwned (trace ++ bodyTrace))⟩, ?_⟩
    · change n + count + 12 ≤ 64 + periodCost s * s.bytes.size + 14 * s.length
      omega
    · refine ⟨capacity, ?_⟩
      rw [reference]
      exact ⟨status, result.finished, consumed, offset, size, bytes⟩
    · rw [CallSchedule, ite_eq_right short]
      exact ⟨bodyTrace, bodySchedule, by rw [beginTrace, endTrace, reference, List.append_assoc] <;> rfl⟩

theorem completionTracePublic {l r : Invocation} (same : PublicEq l r) (result : Except Refusal (ByteArray × Nat)) :
    completionTrace l result = completionTrace r result := by
  cases result <;> simp only [completionTrace, frameRegion, same.code, same.stack, same.output, same.consumed]

theorem capacityEntryTracePublic {l r : Invocation} (same : PublicEq l r) : capacityEntryTrace l = capacityEntryTrace r := by
  rw [capacityEntryTrace, capacityEntryTrace, prologuePublic same, same.code, same.input, same.wanted, same.output, same.capacity]

theorem callSchedulePublic {l r : Invocation} {leftChunk rightChunk : ChunkObserver} {first second : List Access}
    (same : PublicEq l r)
    (compare : ∀ used out a b, leftChunk used out a → rightChunk used out b → a = b)
    (left : CallSchedule l leftChunk first) (right : CallSchedule r rightChunk second) : first = second := by
  unfold CallSchedule at left right
  have sameLimits : l.capacity < 24 + l.length ↔ r.capacity < 24 + r.length := by rw [same.capacity, same.length]
  by_cases short : l.capacity < 24 + l.length
  · rw [ite_eq_left short] at left
    rw [ite_eq_left (sameLimits.mp short)] at right
    rw [left, right, capacityEntryTracePublic same, completionTracePublic same]
  · have notShort : ¬r.capacity < 24 + r.length := fun h => short (sameLimits.mpr h)
    rw [ite_eq_right short] at left
    rw [ite_eq_right notShort] at right
    obtain ⟨leftTrace, leftBody, rfl⟩ := left
    obtain ⟨rightTrace, rightBody, rfl⟩ := right
    have count := congrArg ByteArray.size same.stream
    rw [← count] at rightBody
    have tail := loopSchedulePublic same compare l.bytes.size 0 ByteArray.empty leftBody rightBody
    have outcome : frameUncompress l.bytes l.length l.capacity = frameUncompress r.bytes r.length r.capacity := by
      rw [same.stream, same.length, same.capacity]
    rw [capacityEntryTracePublic same, same.code, tail, outcome, completionTracePublic same]

end Snappy.FrameUncompress.ARM64
