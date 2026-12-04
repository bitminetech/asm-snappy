import SnappyProofs.FrameUncompress.ARM64HeaderPhase
import SnappyProofs.FrameUncompress.ARM64ScalarRows

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 23000
set_option maxHeartbeats 6500000

structure BodyAt (origin : Invocation) (s : State) (used : Nat) (out : ByteArray) (tag : UInt8) (size : Nat) : Prop where
  ready : LoopReady origin (s.setPC (origin.code + 88#64)) used out
  atPC : s.pc = origin.code + (if tag = 255 then 408#64 else if 1 < tag.toNat then 452#64 else 184#64)
  kind : s.readReg32 .x10 = tag.toBitVec.zeroExtend 32
  address : s.readReg64 .x12 = origin.data + BitVec.ofNat 64 (used + 4)
  length : (s.readReg64 .x28).toNat = size
  fits : used + 4 + size ≤ origin.bytes.size

theorem dispatchBody {origin : Invocation} {s : State} {used size : Nat} {out : ByteArray} {tag : UInt8}
    (entry : Entry origin) (head : CheckedHeader origin s used out tag size) :
    ∃ after count trace, ActualPath origin count trace s after ∧ count ≤ 6 ∧ BodyAt origin after used out tag size ∧
      (∀ earlier, Owned origin earlier trace) ∧ trace = sequentialFetch origin.code
        (if tag = 255 then [40, 41, 42, 43] else [40, 41, 42, 43, 44, 45]) := by
  obtain ⟨rows, after, step, count, route, address, _, normalized, listed⟩ :=
    checkChunkType (s := s) head.loop.frame.image head.loop.frame.running head.atBody
  subst after
  let final := chunkDispatched origin.code s
  have observation := chunkDispatchView origin.code s
  have ready : LoopReady origin (final.setPC (origin.code + 88#64)) used out :=
    head.loop.readOnly (after := final) observation.memory observation.stack observation.running
      observation.vectors observation.register
  have tagNat : (s.readReg32 .x10).toNat = tag.toNat := by
    rw [head.tagValue, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 32),
      UInt8.toNat_toBitVec]
  have selected : s.readReg32 .x10 = 255#32 ↔ tag = 255 := by
    constructor
    · intro eq
      rw [eq] at tagNat
      exact UInt8.toNat_inj.mp tagNat.symm
    · intro eq
      rw [head.tagValue, eq]
      rfl
  have atPC : final.pc = origin.code + (if tag = 255 then 408#64 else if 1 < tag.toNat then 452#64 else 184#64) := by
    simpa only [selected, tagNat] using route
  have type : final.readReg32 .x10 = tag.toBitVec.zeroExtend 32 := by
    have same : final.readReg32 .x10 = s.readReg32 .x10 := by
      unfold final chunkDispatched
      split <;> rfl
    exact same.trans head.tagValue
  have index : s.readReg64 .x24 = BitVec.ofNat 64 used := by
    have index : (s.readReg64 .x24).toNat = used := head.loop.index
    have fit : used < 2 ^ 64 := by rw [← index]; exact (s.readReg64 .x24).isLt
    apply BitVec.eq_of_toNat_eq
    rw [index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  have input : s.readReg64 .x19 = origin.data := head.loop.input
  rw [input, index, BitVec.add_assoc, ← BitVec.ofNat_add] at address
  have length := (congrArg (fun a : Addr => a.toNat) observation.bodySize).trans head.extent
  have chosen : rows.map (fun row => row.1.val) = (if tag = 255 then [40, 41, 42, 43] else [40, 41, 42, 43, 44, 45]) := by
    by_cases yes : tag = 255
    · simpa only [ite_eq_left yes, ite_eq_left (selected.mpr yes)] using listed
    · have no : s.readReg32 .x10 ≠ 255#32 := fun found => yes (selected.mp found)
      simpa only [ite_eq_right yes, ite_eq_right no] using listed
  have pure : ∀ site : Site, site.val ∈ [40, 41, 42, 43, 44, 45] → (decoded site).any noData = true := by decide +kernel
  have covers (site : Site) (inside : site.val ∈ (if tag = 255 then [40, 41, 42, 43] else [40, 41, 42, 43, 44, 45])) :
      (decoded site).any noData = true := by
    apply pure
    split at inside
    · exact List.mem_append_left [44, 45] inside
    · exact inside
  obtain ⟨actual, owned⟩ := stepsOnly entry step chosen covers
  exact ⟨final, rows.length, _, actual, count, ⟨ready, atPC, type, address, length, head.fits⟩, owned, rfl⟩

end Snappy.FrameUncompress.ARM64
