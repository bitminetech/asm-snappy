import SnappyProofs.FrameUncompress.ARM64Preamble
import SnappyProofs.FrameUncompress.ARM64DataLimit

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyReference
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 24000
set_option maxHeartbeats 6900000

private theorem compressedLimitState (base : Addr) (s : State) :
    LoopView s (compressedLimits base s) ∧
    (compressedLimits base s).readReg64 .x4 = s.readReg64 .x4 ∧
    (compressedLimits base s).readReg64 .x5 = s.readReg64 .x5 := by
  have keep : ∀ i : BitVec 5, i ≠ 15#5 → (compressedLimits base s).regs.regs i = s.regs.regs i := by
    intro i avoid
    unfold compressedLimits
    split <;> simp [lengthTest, subtractFlags, remainingOutput, State.setPC, State.setPState,
      State.advancePC, State.writeReg64, RegFile.write, avoid]
  unfold compressedLimits
  by_cases large : 65536 < (s.readReg64 .x4).toNat
  · rw [ite_eq_left large]
    exact ⟨⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, rfl⟩, rfl, rfl⟩
  · rw [ite_eq_right large]
    have live : SameLoopRegisters (compressedLimits base s) s := by
      intro i lo hi
      exact keep i (by intro eq; subst i; contradiction)
    have x28 : (compressedLimits base s).readReg64 .x28 = s.readReg64 .x28 := keep 28 (by decide)
    have x4 : (compressedLimits base s).readReg64 .x4 = s.readReg64 .x4 := keep 4 (by decide)
    have x5 : (compressedLimits base s).readReg64 .x5 = s.readReg64 .x5 := keep 5 (by decide)
    rw [compressedLimits, ite_eq_right large] at live x28 x4 x5
    exact ⟨⟨rfl, rfl, rfl, rfl, live, x28⟩, x4, x5⟩

def chunkFlags (declared available : Nat) : PState :=
  (AddWithCarry64 (BitVec.ofNat 64 declared) (~~~BitVec.ofNat 64 available) true).2

private theorem wordOfNat {word : Addr} {n : Nat} (size : word.toNat = n) : word = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← size, Nat.mod_eq_of_lt word.isLt]

inductive CompressedCheck (origin : Invocation) (s : State) (used : Nat) (out : ByteArray)
    (size declared consumed : Nat) (input : List UInt8) : Prop
  | rejected (reason : Refusal) (proof : LoopFailure origin s reason)
      (status : if 65536 < declared then reason = .chunkLength else
        LoopNeed origin out < declared ∧ reason = .tooLong)
  | accepted (state : ParsedAt origin s used out size declared consumed input)
      (target : s.pc = origin.code + 328#64) (limit : declared ≤ 65536) (quota : out.size + declared ≤ origin.length)
      (flags : s.pstate = chunkFlags declared (LoopNeed origin out))

theorem routeCompressedLimits {origin : Invocation} {s : State} {used size declared consumed : Nat}
    {out : ByteArray} {input : List UInt8} (entry : Entry origin)
    (pre : ParsedAt origin s used out size declared consumed input) (atLimits : s.pc = origin.code + 308#64) :
    ∃ final count trace, ActualPath origin count trace s final ∧ count ≤ 5 ∧
      CompressedCheck origin final used out size declared consumed input ∧
      (∀ earlier, Owned origin earlier trace) ∧ trace = sequentialFetch origin.code
        (if 65536 < declared then [77, 78] else [77, 78, 79, 80, 81]) := by
  have minimum : (s.readReg64 .x25).toNat ≤ (s.readReg64 .x21).toNat := by
    rw [show (s.readReg64 .x25).toNat = out.size from pre.ready.produced,
      show (s.readReg64 .x21).toNat = origin.length from pre.ready.wanted]
    exact pre.ready.outputRange
  obtain ⟨rows, path, cost, route, listed⟩ := checkCompressedLimits (s := s)
    pre.ready.frame.image pre.ready.frame.running atLimits minimum
  let final := compressedLimits origin.code s
  obtain ⟨view, len, usedHeader⟩ := compressedLimitState origin.code s
  have same : LoopReady origin (final.setPC (origin.code + 88#64)) used out :=
    pre.ready.readOnly (after := final) view.memory view.stack view.running view.vectors view.register
  rw [pre.declaredValue, show (s.readReg64 .x25).toNat = out.size from pre.ready.produced,
    show (s.readReg64 .x21).toNat = origin.length from pre.ready.wanted] at route
  change final.pc = origin.code + lengthRoute declared (LoopNeed origin out) 328#64 at route
  rw [pre.declaredValue] at listed
  have pure : ∀ site : Site, site.val ∈ [77, 78, 79, 80, 81] → (decoded site).any noData = true := by decide +kernel
  have covers (site : Site) (inside : site.val ∈ (if 65536 < declared then [77, 78] else [77, 78, 79, 80, 81])) :
      (decoded site).any noData = true := by
    apply pure
    split at inside
    · exact List.mem_append_left [79, 80, 81] inside
    · exact inside
  obtain ⟨actual, owns⟩ := stepsOnly entry path listed covers
  refine ⟨final, rows.length, _, actual, cost, ?_, owns, rfl⟩
  by_cases large : 65536 < declared
  · have pc : final.pc = refusalAddress origin.code .chunkLength := by rwa [lengthRoute, ite_eq_left large] at route
    exact .rejected .chunkLength (checkedLoopFailure same _ pc (by decide)) (by rw [ite_eq_left large])
  · by_cases past : LoopNeed origin out < declared
    · have pc : final.pc = refusalAddress origin.code .tooLong := by
        rwa [lengthRoute, ite_eq_right large, ite_eq_left past] at route
      exact .rejected .tooLong (checkedLoopFailure same _ pc (by decide)) (by rw [ite_eq_right large]; exact ⟨past, rfl⟩)
    · have pc : final.pc = origin.code + 328#64 := by
        rwa [lengthRoute, ite_eq_right large, ite_eq_right past] at route
      have bodyLength := (congrArg (fun a : Addr => a.toNat) view.bodySize).trans pre.body
      have readLow : final.mem.read64 (final.sp + 96#64) = origin.data + BitVec.ofNat 64 (used + 8) := by
        rw [view.memory, view.stack]
        exact pre.beginWord
      have readHigh : (final.mem.read64 (final.sp + 104#64)).toNat = size - 4 := by
        rw [view.memory, view.stack]
        exact pre.sizeWord
      have digest : final.mem.read32 (final.sp + 128#64) =
          origin.cpu.mem.read32 (origin.data + BitVec.ofNat 64 (used + 4)) := by
        rw [view.memory, view.stack]
        exact pre.digest
      have quota : out.size + declared ≤ origin.length := by
        have h := pre.ready.outputRange
        unfold LoopNeed at past
        omega
      have flags : final.pstate = chunkFlags declared (LoopNeed origin out) := by
        let checked := lengthTest origin.code s .x4 65536#64 316#64 520#64
        let live := remainingOutput checked
        have d : live.readReg64 .x4 = BitVec.ofNat 64 declared := wordOfNat pre.declaredValue
        have v : live.readReg64 .x15 = BitVec.ofNat 64 (LoopNeed origin out) := by
          apply wordOfNat
          change (s.readReg64 .x21 - s.readReg64 .x25).toNat = _
          rw [BitVec.toNat_sub_of_le minimum]
          change (s.readReg64 .x21).toNat - (s.readReg64 .x25).toNat = origin.length - out.size
          rw [show (s.readReg64 .x21).toNat = origin.length from pre.ready.wanted,
            show (s.readReg64 .x25).toNat = out.size from pre.ready.produced]
        have notLarge : ¬65536 < (s.readReg64 .x4).toNat := fun h => large (pre.declaredValue ▸ h)
        change (compressedLimits origin.code s).pstate = _
        rw [compressedLimits, ite_eq_right notLarge]
        change (AddWithCarry64 (live.readReg64 .x4) (~~~live.readReg64 .x15) true).2 = _
        rw [d, v]
        rfl
      exact .accepted ⟨same, (congrArg (fun a : Addr => a.toNat) len).trans pre.declaredValue,
        (congrArg (fun a : Addr => a.toNat) usedHeader).trans pre.count, bodyLength,
        pre.inSource, pre.hasChecksum, readLow, readHigh, digest, pre.parsed⟩ pc (by omega) quota flags

end Snappy.FrameUncompress.ARM64
