import SnappyProofs.FrameCompress.ARM64LoopState

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.GetUncompressedLength.ARM64 (disjointOffsets StackReadable StackSaved)
open Snappy.ReadLength.ARM64 (Region)

private theorem distinctStackByte (base : Addr) {i off j : Nat}
    (old : i < 96) (fresh : 96 ≤ off) (store : off + j < 128) :
    base + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 off + BitVec.ofNat 64 j := by
  intro same
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at same
  have natural := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp same)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at natural
  omega

theorem before_emit_unchanged {s : Invocation} {cpu afterChecksum ready finish : State}
    {position width : Nat} {encoded : ByteArray} {count : Nat} {trace : List Snappy.CompressBlock.ARM64.Access}
    (entry : Entry s) (chunk : ChunkWork s cpu position width)
    (checked : ChecksumComplete s cpu afterChecksum position width)
    (prepared : PreparedEncoder s afterChecksum ready position width)
    (result : Snappy.CompressBlock.ARM64.CallResult (blockBase s.place.code) ready finish encoded count trace) :
    (∀ i < s.place.target.size, finish.mem.cells (targetOffset s.place i) = cpu.mem.cells (targetOffset s.place i)) ∧
    (∀ i < 96, finish.mem.cells (stackFloor s.cpu + BitVec.ofNat 64 i) =
      cpu.mem.cells (stackFloor s.cpu + BitVec.ofNat 64 i)) := by
  have effects := after_block_effects entry prepared.grants result
  have checksumSP := checked.stack.trans chunk.checksum.saved
  have frameValid := entry.region_valid (frameRegion s) (by simp)
  have scratchValid := entry.region_valid s.place.scratch (by simp)
  have targetValid := entry.region_valid s.place.target (by simp)
  have n := prepared.grants.preLength
  have available := chunk.capacity
  have within := entry.scratchFits
  have blockFits : blockOffset + 3 ≤ s.place.scratch.size := by
    change 32776 + 3 ≤ s.place.scratch.size
    change 109272 ≤ s.place.scratchCapacity at available
    omega
  have scratchOut {r : Region} (valid : r.valid) (separate : s.place.scratch.disjoint r) (i : Nat)
      (inside : i < r.size) :
      ∀ j < (Snappy.FrameCompress.preamble width).length, r.base + BitVec.ofNat 64 i ≠
        s.place.scratch.base + BitVec.ofNat 64 blockOffset + BitVec.ofNat 64 j := by
    intro j range
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Ne.symm (disjointOffsets scratchValid valid separate (i := blockOffset + j) (by omega) inside)
  constructor
  · intro i inside
    have elsewhere (off : Nat) (bound : off + 8 ≤ 128) :
        ∀ j < 8, targetOffset s.place i ≠ stackFloor s.cpu + BitVec.ofNat 64 off + BitVec.ofNat 64 j := by
      intro j spare
      rw [targetOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact Ne.symm (disjointOffsets frameValid targetValid (entry.stackSeparate s.place.target (by simp))
        (i := off + j) (by change off + j < 128; omega) inside)
    have keeps := effects.target i inside
    change finish.mem.cells (targetOffset s.place i) = ready.mem.cells (targetOffset s.place i) at keeps
    rw [keeps, prepared.memory, blockCursorSlot, checksumSP,
      write64_cells_outside _ _ _ _ (elsewhere 120 (by decide)),
      writePreambleBytes_outside afterChecksum.mem _ (targetOffset s.place i) _ (scratchOut targetValid (entry.scratchSeparate s.place.target (by simp)) i inside),
      checked.checksum]
    simp only [spanAt, checksumAt, chunk.checksum.saved, BitVec.add_assoc (stackFloor s.cpu) 96#64 8#64,
      show 96#64 + 8#64 = 104#64 from rfl]
    rw [write64_cells_outside _ _ _ _ (elsewhere 112 (by decide)),
      write64_cells_outside _ _ _ _ (elsewhere 104 (by decide)),
      write64_cells_outside _ _ _ _ (elsewhere 96 (by decide))]
  · intro i inside
    have reverse : s.place.scratch.disjoint (frameRegion s) := by
      have other := entry.stackSeparate s.place.scratch (by simp)
      unfold Region.disjoint at *
      omega
    have distinct : ∀ offset, 96 ≤ offset → offset + 8 ≤ 128 → ∀ j < 8,
        stackFloor s.cpu + BitVec.ofNat 64 i ≠ stackFloor s.cpu + BitVec.ofNat 64 offset + BitVec.ofNat 64 j :=
      fun offset bound endAt j lane => distinctStackByte _ inside bound (by omega)
    rw [effects.stack i (by omega), prepared.memory, blockCursorSlot, checksumSP,
      write64_cells_outside _ _ _ _ (distinct 120 (by decide) (by decide)),
      writePreambleBytes_outside afterChecksum.mem _ (stackFloor s.cpu + BitVec.ofNat 64 i) _ (scratchOut frameValid reverse i (by change i < 128; omega)),
      checked.checksum]
    simp only [spanAt, checksumAt, chunk.checksum.saved, BitVec.add_assoc (stackFloor s.cpu) 96#64 8#64,
      show 96#64 + 8#64 = 104#64 from rfl]
    rw [write64_cells_outside _ _ _ _ (distinct 112 (by decide) (by decide)),
      write64_cells_outside _ _ _ _ (distinct 104 (by decide) (by decide)),
      write64_cells_outside _ _ _ _ (distinct 96 (by decide) (by decide))]

end Snappy.FrameCompress.ARM64
