import SnappyProofs.FrameUncompress.ARM64DataPrelude
import SnappyProofs.FrameUncompress.ARM64DataLimit
import SnappyProofs.FrameUncompress.ARM64RawData
import SnappyProofs.FrameUncompress.ARM64NonData

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyReference
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 24000
set_option maxHeartbeats 6500000

theorem rawLimitState (base : Addr) (s : State) :
    LoopView s (rawLimits base s) ∧
      (rawLimits base s).readReg64 .x12 = s.readReg64 .x12 ∧
      (rawLimits base s).readReg64 .x14 = s.readReg64 .x14 := by
  unfold rawLimits
  split <;> exact ⟨⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, rfl⟩, rfl, rfl⟩

inductive RawCheck (origin : Invocation) (s : State) (used : Nat) (out : ByteArray) (size : Nat) : Prop
  | rejected (reason : Refusal) (proof : LoopFailure origin s reason)
      (refusal : if 65536 < size - 4 then reason = .chunkLength else
        LoopNeed origin out < size - 4 ∧ reason = .tooLong)
  | accepted (state : RawReady origin s used out size)
      (within : size - 4 ≤ 65536)

theorem routeRawLimits {origin : Invocation} {s : State} {used size : Nat} {out : ByteArray}
    (entry : Entry origin) (data : DataAt origin s used out 1 size) :
    ∃ final count trace, ActualPath origin count trace s final ∧ count ≤ 4 ∧
      RawCheck origin final used out size ∧
      (final.mem.read32 (final.sp + 128#64) =
        origin.cpu.mem.read32 (origin.data + BitVec.ofNat 64 (used + 4))) ∧
      (∀ earlier, Owned origin earlier trace) ∧ trace = sequentialFetch origin.code
        (if 65536 < size - 4 then [53, 54] else [53, 54, 55, 56]) := by
  have start : s.pc = origin.code + 212#64 := data.pc
  obtain ⟨rows, path, time, route, listed⟩ := checkRawLimits (s := s) data.ready.frame.image data.ready.frame.running start
  let final := rawLimits origin.code s
  obtain ⟨view, ptr, length⟩ := rawLimitState origin.code s
  have same : LoopReady origin (final.setPC (origin.code + 88#64)) used out :=
    data.ready.readOnly (after := final) view.memory view.stack view.running view.vectors view.register
  have digest : final.mem.read32 (final.sp + 128#64) =
      origin.cpu.mem.read32 (origin.data + BitVec.ofNat 64 (used + 4)) := by
    rw [view.memory, view.stack]
    exact data.digest
  rw [data.payloadSize, data.quota] at route
  rw [data.payloadSize] at listed
  have pure : ∀ site : Site, site.val ∈ [53, 54, 55, 56] → (decoded site).any noData = true := by decide +kernel
  have covers (site : Site) (inside : site.val ∈ (if 65536 < size - 4 then [53, 54] else [53, 54, 55, 56])) :
      (decoded site).any noData = true := by
    apply pure
    split at inside
    · exact List.mem_append_left [55, 56] inside
    · exact inside
  obtain ⟨actual, owns⟩ := stepsOnly entry path listed covers
  refine ⟨final, rows.length, _, actual, time, ?_, digest, owns, rfl⟩
  by_cases large : 65536 < size - 4
  · have failure : final.pc = refusalAddress origin.code .chunkLength := by
      change final.pc = origin.code + 520#64
      rw [lengthRoute, ite_eq_left large] at route
      exact route
    exact .rejected .chunkLength (checkedLoopFailure same _ failure (by decide)) (by simp only [large, ite_true])
  · by_cases past : LoopNeed origin out < size - 4
    · have failure : final.pc = refusalAddress origin.code .tooLong := by
        change final.pc = origin.code + 544#64
        rw [lengthRoute, ite_eq_right large, ite_eq_left past] at route
        exact route
      exact .rejected .tooLong (checkedLoopFailure same _ failure (by decide))
        (by simp only [ite_eq_right large, past, and_self])
    · have next : final.pc = origin.code + 228#64 := by
        rw [lengthRoute, ite_eq_right large, ite_eq_right past] at route
        exact route
      have extent := (congrArg (fun a : Addr => a.toNat) view.bodySize).trans data.bodySize
      have sizeEq := (congrArg (fun a : Addr => a.toNat) length).trans data.payloadSize
      have room := data.ready.outputRange
      unfold LoopNeed at past
      exact .accepted ⟨same, next, extent, ptr.trans data.payload, sizeEq, data.inSource, by omega,
        data.hasChecksum⟩ (by omega)

end Snappy.FrameUncompress.ARM64
