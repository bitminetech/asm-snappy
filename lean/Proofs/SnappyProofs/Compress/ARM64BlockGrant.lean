import SnappyProofs.Compress.ARM64Memory
import SnappyProofs.Compress.ARM64BlockArguments

namespace Snappy.Compress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.CompressBlock.ARM64 (TightCallEntry callSource callCount callOutput tightOutput outputBudget)
open Snappy.ReadLength.ARM64 (Region)

structure ChunkGrant (start : Invocation) (s : State) (consumed count written : Nat) : Prop where
  pc : s.pc = blockBase start.cpu.pc
  running : s.status = .Running
  stack : s.sp = (frameRegion start).base
  link : s.readReg64 .lr = start.cpu.pc + 208#64
  descriptor : s.readReg64 .x0 = spanAt s
  table : s.readReg64 .x1 = start.place.scratch.base + 8#64
  cursor : s.readReg64 .x2 = blockCursorSlot s
  geometry : callSource s = start.place.source.base + BitVec.ofNat 64 consumed
  size : callCount s = count
  output : callOutput s = start.place.target.base + BitVec.ofNat 64 (24 + written)
  descriptorRead : s.mem.canRead (s.readReg64 .x0) 8 = true
  lengthRead : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true
  cursorRead : s.mem.canRead (s.readReg64 .x2) 8 = true
  memory : MemoryKept start s.mem
  sourceFits : consumed + count ≤ start.place.input.size
  chunkFits : count ≤ 65536
  scratchFits : 32776 ≤ start.place.scratchCapacity
  outputFits : 24 + written + tightOutput count ≤ start.place.outputCapacity

theorem ChunkGrant.source_part {start : Invocation} {s : State} {consumed count written : Nat}
    (h : ChunkGrant start s consumed count written) (entry : Entry start) {i : Nat} (inside : i < count) :
    RegionByte start.place.source (callSource s + BitVec.ofNat 64 i) := by
  rw [h.geometry]
  exact RegionByte.nested (Nat.le_trans h.sourceFits entry.inputFits) inside

theorem ChunkGrant.scratch_part {start : Invocation} {s : State} {consumed count written : Nat}
    (h : ChunkGrant start s consumed count written) {i : Nat} (inside : i < 32768) :
    CapacityByte start.place.scratch start.place.scratchCapacity (s.readReg64 .x1 + BitVec.ofNat 64 i) := by
  rw [h.table]
  exact CapacityByte.nested (by decide : 8 ≤ 8) h.scratchFits inside

theorem ChunkGrant.output_part {start : Invocation} {s : State} {consumed count written : Nat}
    (h : ChunkGrant start s consumed count written) {i : Nat} (inside : i < tightOutput count) :
    CapacityByte start.place.target start.place.outputCapacity (callOutput s + BitVec.ofNat 64 i) := by
  rw [h.output]
  exact CapacityByte.nested (by omega : 8 ≤ 24 + written) h.outputFits inside

theorem ChunkGrant.cursor_part {start : Invocation} {s : State} {consumed count written : Nat}
    (h : ChunkGrant start s consumed count written) {i : Nat} (inside : i < 8) :
    RegionByte (frameRegion start) (s.readReg64 .x2 + BitVec.ofNat 64 i) := by
  rw [h.cursor, blockCursorSlot, h.stack]
  exact RegionByte.nested (offset := 96) (width := 8) (by change 96 + 8 ≤ 128; decide) inside

theorem ChunkGrant.entry {start : Invocation} {s : State} {consumed count written : Nat}
    (grant : ChunkGrant start s consumed count written) (caller : Entry start) :
    TightCallEntry (blockBase start.cpu.pc) s := by
  have cursorWrite : s.mem.canWrite (s.readReg64 .x2) 8 = true := by
    rw [grant.cursor, blockCursorSlot, grant.stack]
    exact grant.memory.stack_writable caller 96 (by decide)
  have scratchRange : (s.readReg64 .x1).toNat + 32768 < 2 ^ 64 := by
    rw [grant.table, BitVec.toNat_add]
    have top := caller.scratchBelowTop
    have enough := Nat.le_trans grant.scratchFits caller.scratchFits
    change (start.place.scratch.base.toNat + 8) % 2^64 + 32768 < 2^64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨grant.memory.block_image caller, grant.running, grant.pc, grant.descriptorRead, grant.lengthRead,
    grant.cursorRead, cursorWrite, ?_, ?_, grant.size ▸ grant.chunkFits, scratchRange, ?_, ?_, ?_, ?_, ?_⟩
  · intro i lane
    exact caller.block_not_written (.inl (grant.cursor_part lane))
  · rw [grant.size]
    intro i hi j hj addr
    exact RegionByte.separate caller.frame_valid caller.target_valid (caller.stackSeparate _ (by simp))
      (grant.cursor_part hi) (addr ▸ CapacityByte.inRegion caller.capacityFits (grant.output_part hj))
  · rw [grant.size]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro off width fit
      rw [grant.geometry, BitVec.add_assoc, ← BitVec.ofNat_add]
      have small : consumed + off + width ≤ start.place.input.size := by have := grant.sourceFits; omega
      exact grant.memory.borrow_read caller (r := start.place.source) (by simp [borrowed])
        (consumed + off) width (Nat.le_trans small caller.inputFits) (caller.sourceRead _ _ small)
    · intro off width fit
      rw [grant.table, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 by rfl, ← BitVec.ofNat_add]
      exact (allPerm_eq grant.memory.permissions _ _ _).trans
        (allPerm_slice caller.scratchRead (8 + off) width (by have := grant.scratchFits; omega))
    · intro off width fit
      rw [grant.table, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 by rfl, ← BitVec.ofNat_add]
      exact (allPerm_eq grant.memory.permissions _ _ _).trans
        (caller.scratchWrite (8 + off) width (by omega) (by have := grant.scratchFits; omega))
    · intro i inside
      exact caller.block_not_written (.inr (.inl (grant.scratch_part inside)))
    · intro i hi j hj same
      exact caller.borrow_immutable (r := start.place.source) (by simp [borrowed]) (grant.source_part caller hi)
        (same.symm ▸ .inr (.inl (grant.scratch_part hj)))
  · rw [grant.size]
    refine ⟨?_, ?_⟩
    · intro off width fit
      rw [grant.output, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (allPerm_eq grant.memory.permissions _ _ _).trans
        (caller.outputWrite (24 + written + off) width (by omega) (by have fits := grant.outputFits; change 24 + written + outputBudget 3 count ≤ _ at fits; omega))
    · intro i inside
      exact caller.block_not_written (.inr (.inr (grant.output_part inside)))
  · rw [grant.size]
    intro i hi j hj same
    exact caller.borrow_immutable (r := start.place.source) (by simp [borrowed]) (grant.source_part caller hi)
      (same.symm ▸ .inr (.inr (grant.output_part hj)))
  · rw [grant.size]
    intro i hi j hj same
    exact RegionByte.separate caller.scratch_valid caller.target_valid (caller.scratchSeparate _ (by simp))
      (CapacityByte.inRegion caller.scratchFits (grant.scratch_part hi))
      (same.symm ▸ CapacityByte.inRegion caller.capacityFits (grant.output_part hj))
  · unfold Snappy.CompressBlock.ARM64.ReturnOutside
    rw [grant.link]
    exact return_block

end Snappy.Compress.ARM64
