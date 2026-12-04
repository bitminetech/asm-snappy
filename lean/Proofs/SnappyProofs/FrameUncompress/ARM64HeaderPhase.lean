import SnappyProofs.FrameUncompress.ARM64SkipChunk
import SnappyProofs.FrameUncompress.ARM64LoopExecution

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyReference
open Snappy.ReadLength.ARM64 (containsOffset)
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 24000
set_option maxHeartbeats 7000000

def chunkHeaderRefusal (first : Bool) (tag : UInt8) (available size : Nat) : Option Refusal :=
  if first && tag != 255 then some .streamIdentifier
  else if 2 ≤ tag.toNat ∧ tag.toNat < 128 then some .unskippableChunk
  else if available < size then some .truncated
  else none

private theorem listedHeader {origin : Invocation} {used : Nat} {tag low middle high : UInt8} {rest : List UInt8}
    (layout : remainingBytes origin used = tag :: low :: middle :: high :: rest) :
    HeaderBytes origin used tag low middle high := by
  have listed : ∀ i (valid : i < 4) (fits : used + i < origin.bytes.size),
      origin.bytes[used + i]'fits =
        (tag :: low :: middle :: high :: rest)[i]'(by simp only [List.length_cons]; omega) := by
    intro i valid fits
    have inList : i < (remainingBytes origin used).length := by
      rw [layout]
      simp only [List.length_cons]
      omega
    have dataView : (remainingBytes origin used)[i]'inList = origin.bytes[used + i]'fits := by
      simp only [remainingBytes, EthLib.Base.toList_eq_data_toList, List.getElem_drop, Array.getElem_toList]
      rfl
    rw [← dataView]
    simp only [layout]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have matchBytes := listed 0 (by decide) (by omega)
    simpa only [Nat.add_zero, List.getElem_cons_zero] using matchBytes
  · intro h
    exact listed 1 (by decide) h
  · intro h
    exact listed 2 (by decide) h
  · intro h
    exact listed 3 (by decide) h

structure CheckedHeader (origin : Invocation) (s : State) (used : Nat) (out : ByteArray) (tag : UInt8) (size : Nat) : Prop where
  atBody : s.pc = origin.code + 160#64
  loop : LoopReady origin (s.setPC (origin.code + 88#64)) used out
  tagValue : s.readReg32 .x10 = tag.toBitVec.zeroExtend 32
  extent : (s.readReg64 .x28).toNat = size
  fits : used + 4 + size ≤ origin.bytes.size
  acceptedType : ¬ (2 ≤ tag.toNat ∧ tag.toNat < 128)

private theorem headerGrants {origin : Invocation} {used : Nat} {tag : UInt8} (entry : Entry origin)
    (fits : used + 4 ≤ origin.bytes.size) {rows : List Row}
    (trace : NativeTrace rows = sequentialFetch origin.code [22, 23, 24, 25, 26] ++
      (headerReadTrace origin.code (origin.data + BitVec.ofNat 64 used) ++
        headerDispatchTrace origin.code (decide (used = 0)) tag)) : NativeGrants origin rows := by
  unfold NativeGrants
  rw [trace]
  have word : DataGrants origin [⟨.read, origin.data + BitVec.ofNat 64 used, 4⟩] := by
    intro event observed
    obtain rfl := List.mem_singleton.mp observed
    constructor
    · intro _
      exact .inl ⟨dataRegion origin, by simp [borrowedRegions],
        containsOffset (entry.valid _ (by simp [borrowedRegions])) (i := used) fits (by change 0 < 4; decide)⟩
    · intro impossible
      cases impossible
  have read : DataGrants origin (headerReadTrace origin.code (origin.data + BitVec.ofNat 64 used)) :=
    ((DataGrants.fetch _ _).append word).append (DataGrants.fetch _ _)
  refine (DataGrants.fetch _ _).append (read.append ?_)
  unfold headerDispatchTrace
  apply (DataGrants.fetch _ _).append
  split
  · intro access impossible
    cases impossible
  · apply (DataGrants.fetch _ _).append
    split
    · intro access impossible
      cases impossible
    · exact DataGrants.fetch _ _

theorem readListedHeader {origin : Invocation} {s : State} {used : Nat} {out : ByteArray}
    {tag low middle high : UInt8} {rest : List UInt8}
    (entry : Entry origin) (ready : LoopReady origin s used out) (need : out.size < origin.length)
    (layout : remainingBytes origin used = tag :: low :: middle :: high :: rest) :
    let size := EthLib.Base.ByteOrder.ofLE #v[low, middle, high]
    ∃ final count events, ActualPath origin count events s final ∧ count ≤ 18 ∧
      (∀ earlier, Owned origin earlier events) ∧
      events = sequentialFetch origin.code [22, 23, 24, 25, 26] ++
        (headerReadTrace origin.code (origin.data + BitVec.ofNat 64 used) ++
          headerDispatchTrace origin.code (decide (used = 0)) tag) ∧
      match chunkHeaderRefusal (decide (used = 0)) tag rest.length size with
      | none => CheckedHeader origin final used out tag size
      | some reason => LoopFailure origin final reason := by
  let size := EthLib.Base.ByteOrder.ofLE #v[low, middle, high]
  have restSize : origin.bytes.size - used - 4 = rest.length := by
    have all := remainingBytesSize origin used
    rw [layout] at all
    simp only [List.length_cons] at all
    omega
  have fits : used + 4 ≤ origin.bytes.size := by
    have all := remainingBytesSize origin used
    rw [layout] at all
    simp only [List.length_cons] at all
    omega
  obtain ⟨final, rows, path, bound, view, atPC, observed⟩ :=
    readLoopHeader entry ready need fits (listedHeader layout)
  have continued := ready.readOnly (after := final) view.memory view.stack view.running view.vectors view.regs
  have stable : FrameReady origin final := ⟨continued.frame.image, continued.frame.running, continued.frame.saved,
    continued.frame.frame, continued.frame.aligned, continued.frame.readable, continued.frame.vectors⟩
  change final.pc = origin.code + chunkGuardDestination (decide (used = 0)) tag
    (origin.bytes.size - used - 4) size at atPC
  unfold chunkGuardDestination at atPC
  rw [restSize] at atPC
  refine ⟨final, rows.length, _, wrapperNativePath entry path, bound,
    nativeGrantsOwned entry path (headerGrants entry fits observed), observed, ?_⟩
  by_cases missing : (decide (used = 0) && tag != 255) = true
  · have pc : final.pc = refusalAddress origin.code .streamIdentifier := by
      change final.pc = origin.code + 504#64
      rw [ite_eq_left missing] at atPC
      exact atPC
    rw [chunkHeaderRefusal, ite_eq_left missing]
    exact
      (show LoopFailure origin final .streamIdentifier from
        ⟨stable, continued.memory, pc, by decide, continued.capacity⟩)
  · by_cases reserved : 2 ≤ tag.toNat ∧ tag.toNat < 128
    · have pc : final.pc = refusalAddress origin.code .unskippableChunk := by
        change final.pc = origin.code + 512#64
        rw [ite_eq_right missing, ite_eq_left reserved] at atPC
        exact atPC
      rw [chunkHeaderRefusal, ite_eq_right missing, ite_eq_left reserved]
      exact
        (show LoopFailure origin final .unskippableChunk from
          ⟨stable, continued.memory, pc, by decide, continued.capacity⟩)
    · by_cases past : rest.length < size
      · have pc : final.pc = refusalAddress origin.code .truncated := by
          change final.pc = origin.code + 536#64
          rw [ite_eq_right missing, ite_eq_right reserved, ite_eq_left past] at atPC
          exact atPC
        rw [chunkHeaderRefusal, ite_eq_right missing, ite_eq_right reserved, ite_eq_left past]
        exact
          (show LoopFailure origin final .truncated from
            ⟨stable, continued.memory, pc, by decide, continued.capacity⟩)
      · have pc : final.pc = origin.code + 160#64 := by
          rw [ite_eq_right missing, ite_eq_right reserved, ite_eq_right past] at atPC
          exact atPC
        rw [chunkHeaderRefusal, ite_eq_right missing, ite_eq_right reserved, ite_eq_right past]
        exact (show CheckedHeader origin final used out tag size from
          ⟨pc, continued, view.tag, view.extent, by omega, reserved⟩)

end Snappy.FrameUncompress.ARM64
