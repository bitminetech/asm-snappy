import SnappyProofs.FrameCompress.ARM64EncoderRead

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.GetUncompressedLength.ARM64 (disjointOffsets StackReadable)
open Snappy.CompressBlock.ARM64 (callOutput CallResult Away)
open Snappy.ReadLength.ARM64 (Region)

structure BlockEffects (s : Invocation) (before after : State) : Prop where
  keep : Protected s after.mem
  scratch : ∀ offset < 8, after.mem.cells (s.place.scratch.base + BitVec.ofNat 64 offset) =
    before.mem.cells (s.place.scratch.base + BitVec.ofNat 64 offset)
  target : ∀ offset < s.place.target.size, after.mem.cells (s.place.target.base + BitVec.ofNat 64 offset) =
    before.mem.cells (s.place.target.base + BitVec.ofNat 64 offset)
  stack : ∀ offset < 120, after.mem.cells (stackFloor s.cpu + BitVec.ofNat 64 offset) =
    before.mem.cells (stackFloor s.cpu + BitVec.ofNat 64 offset)

theorem after_block_effects {s : Invocation} {before after : State} {position width prefixLength : Nat}
    {bytes : ByteArray} {count : Nat} {trace : List Snappy.CompressBlock.ARM64.Access}
    (entry : Entry s) (ready : ChunkEncoderReady s before position width prefixLength)
    (result : CallResult (blockBase s.place.code) before after bytes count trace) :
    BlockEffects s before after := by
  have bound := block_result_bound entry ready result
  have fits := scratch_fits ready.maximum
  have prefixFits := ready.preLength
  have capacity := ready.capacity
  have scratchFits := entry.scratchFits
  have scratchValid := entry.region_valid s.place.scratch (by simp)
  have frameValid := entry.region_valid (frameRegion s) (by simp)
  have perm : ∀ a, after.mem.perm a = s.cpu.mem.perm a := fun a =>
    (result.runs.permissions a).trans (ready.immutable.permissions a)
  have outsideScratch {r : Region} (valid : r.valid) (disjoint : s.place.scratch.disjoint r)
      (index : Nat) (within : index < r.size) :
      Away (callOutput before) bytes.size (r.base + BitVec.ofNat 64 index) ∧
      Away (before.readReg64 .x1) 32768 (r.base + BitVec.ofNat 64 index) := by
    constructor
    · intro i lane
      rw [ready.initialOut, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact Ne.symm (disjointOffsets scratchValid valid disjoint
        (i := blockOffset + prefixLength + i) (by omega) within)
    · intro i lane
      rw [ready.table, BitVec.add_assoc]
      change _ ≠ s.place.scratch.base + (BitVec.ofNat 64 8 + BitVec.ofNat 64 i)
      rw [← BitVec.ofNat_add]
      have room : 32776 ≤ s.place.scratch.size := by
        change 109272 ≤ s.place.scratchCapacity at capacity
        omega
      exact Ne.symm (disjointOffsets scratchValid valid disjoint (i := 8 + i) (by omega) within)
  have outsideCursor {r : Region} (valid : r.valid) (disjoint : (frameRegion s).disjoint r)
      (index : Nat) (within : index < r.size) :
      Away (before.readReg64 .x2) 8 (r.base + BitVec.ofNat 64 index) := by
    intro i lane
    rw [ready.cursor, ready.current, BitVec.add_assoc]
    change _ ≠ stackFloor s.cpu + (BitVec.ofNat 64 120 + BitVec.ofNat 64 i)
    rw [← BitVec.ofNat_add]
    exact Ne.symm (disjointOffsets frameValid valid disjoint
      (i := 120 + i) (by change 120 + i < 128; omega) within)
  have immutable : Protected s after.mem := by
    refine ⟨perm, ?_⟩
    intro r member i inside
    have valid := entry.region_valid r (List.mem_append_left _ member)
    have apart := outsideScratch valid (entry.scratchSeparate r (List.mem_append_left _ member)) i inside
    have cursor := outsideCursor valid (entry.stackSeparate r (List.mem_append_left _ member)) i inside
    exact (result.effects _ apart.1 apart.2 cursor).trans (ready.immutable.bytes r member i inside)
  have withinScratch {i j : Nat} (first : i < 8) (later : 8 ≤ j) (room : j < s.place.scratch.size) :
      s.place.scratch.base + BitVec.ofNat 64 i ≠ s.place.scratch.base + BitVec.ofNat 64 j := by
    intro same
    have address := congrArg BitVec.toNat ((BitVec.add_right_inj s.place.scratch.base).mp same)
    have mapped := entry.mapped s.place.scratch (by simp)
    unfold SupportedExtent at mapped
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at address
    omega
  refine ⟨immutable, ?_, ?_, ?_⟩
  · intro i inside
    refine result.effects _ ?_ ?_ (outsideCursor scratchValid (entry.stackSeparate s.place.scratch (by simp)) i (by
      have := entry.scratchHeaderSpace; omega))
    · intro j dst
      rw [ready.initialOut, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact withinScratch inside (by unfold blockOffset tableBytes; omega) (by omega)
    · intro j table
      rw [ready.table, BitVec.add_assoc]
      change _ ≠ s.place.scratch.base + (BitVec.ofNat 64 8 + BitVec.ofNat 64 j)
      rw [← BitVec.ofNat_add]
      apply withinScratch inside (by omega)
      change 109272 ≤ s.place.scratchCapacity at capacity
      omega
  · intro i within
    have valid := entry.region_valid s.place.target (by simp)
    have apart := outsideScratch valid (entry.scratchSeparate s.place.target (by simp)) i within
    exact result.effects _ apart.1 apart.2 (outsideCursor valid (entry.stackSeparate s.place.target (by simp)) i within)
  · intro i within
    have reverse : s.place.scratch.disjoint (frameRegion s) := by
      have normal := entry.stackSeparate s.place.scratch (by simp)
      unfold Region.disjoint at normal ⊢
      omega
    have inside : i < (frameRegion s).size := by change i < 128; omega
    have apart := outsideScratch frameValid reverse i inside
    refine result.effects _ apart.1 apart.2 ?_
    intro j lane same
    rw [ready.cursor, ready.current, BitVec.add_assoc] at same
    change stackFloor s.cpu + BitVec.ofNat 64 i =
      stackFloor s.cpu + (BitVec.ofNat 64 120 + BitVec.ofNat 64 j) at same
    rw [← BitVec.ofNat_add] at same
    have values := congrArg BitVec.toNat ((BitVec.add_right_inj (stackFloor s.cpu)).mp same)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at values
    omega

end Snappy.FrameCompress.ARM64
