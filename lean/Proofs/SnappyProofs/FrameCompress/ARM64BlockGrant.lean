import SnappyProofs.FrameCompress.ARM64ChecksumChunk

namespace Snappy.FrameCompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.ReadLength.ARM64 (Region)
open Snappy.GetUncompressedLength.ARM64 (StackReadable disjointOffsets)
open Snappy.CompressBlock.ARM64 (callCount callSource callOutput CallEntry OutsideCode outputBudget)

structure ChunkEncoderReady (initial : Invocation) (cpu : State) (position width preambleLength : Nat) : Prop where
  current : cpu.sp = stackFloor initial.cpu
  running : cpu.status = .Running
  span : cpu.readReg64 .x0 = cpu.sp + 96#64
  table : cpu.readReg64 .x1 = initial.place.scratch.base + 8#64
  cursor : cpu.readReg64 .x2 = cpu.sp + 120#64
  pc : cpu.pc = blockBase initial.place.code
  link : cpu.readReg64 .lr = initial.place.code + 252#64
  stack : StackReadable cpu.mem cpu.sp
  source : callSource cpu = sourceOffset initial.place position
  count : callCount cpu = width
  initialOut : callOutput cpu = initial.place.scratch.base + BitVec.ofNat 64 (blockOffset + preambleLength)
  maximum : width ≤ 65536
  preLength : preambleLength ≤ 3
  fits : position + width ≤ initial.place.input.size
  capacity : scratchBytes ≤ initial.place.scratchCapacity
  immutable : Protected initial cpu.mem

private theorem pair_scratch_separated {s : Invocation} (entry : Entry s) {i j : Nat}
    (iFits : i < s.place.source.size) (jFits : j < s.place.scratch.size) :
    sourceOffset s.place i ≠ s.place.scratch.base + BitVec.ofNat 64 j := by
  exact Ne.symm (disjointOffsets (entry.region_valid s.place.scratch (by simp))
    (entry.region_valid s.place.source (by simp [borrowed]))
    (entry.scratchSeparate s.place.source (by simp [borrowed])) jFits iFits)

private theorem Entry.scratch_away_from_block {s : Invocation} (entry : Entry s)
    (offset : Nat) (fits : offset < s.place.scratch.size) :
    OutsideCode (blockBase s.place.code) (s.place.scratch.base + BitVec.ofNat 64 offset) := by
  intro site lane laneFits
  have siteFits : site.val < 206 := site.isLt
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Ne.symm (disjointOffsets (entry.region_valid s.place.scratch (by simp))
    (entry.region_valid (blockRegion s.place) (by simp [borrowed, executable]))
    (entry.scratchSeparate (blockRegion s.place) (by simp [borrowed, executable]))
    fits (by change 4 * site.val + lane < 824; omega))

set_option maxHeartbeats 9000000 in
theorem replay_block_grants {s : Invocation} {cpu : State} {position width preambleLength : Nat}
    (entry : Entry s) (images : CalleeImages s.place s.cpu.mem)
    (chunk : ChunkEncoderReady s cpu position width preambleLength) : CallEntry (blockBase s.place.code) cpu := by
  let tableStart := s.place.scratch.base + 8#64
  have widthLimit : width ≤ EthLib.Networking.Snappy.maxChunkLength := chunk.maximum
  have fits := chunk.fits
  have total := entry.inputFits
  have capacity := chunk.capacity
  have scratchMapped := entry.scratchFits
  have maxBound := scratch_fits widthLimit
  have preLength := chunk.preLength
  have outputFits : blockOffset + preambleLength + outputBudget 32 width ≤ s.place.scratchCapacity := by
    change blockOffset + preambleLength + SnappyReference.blockBound width ≤ s.place.scratchCapacity
    omega
  have tableFits : 8 + 32768 ≤ s.place.scratchCapacity := by
    change 109272 ≤ s.place.scratchCapacity at capacity
    omega
  have write : cpu.mem.canWrite s.place.scratch.base s.place.scratchCapacity = true := by
    unfold Memory.canWrite
    rw [allPerm_eq chunk.immutable.permissions]
    exact entry.scratchWrite
  have read : cpu.mem.allPerm (·.r) s.place.scratch.base s.place.scratchCapacity = true := by
    rw [allPerm_eq chunk.immutable.permissions]
    exact entry.scratchRead
  have cursorWrite : cpu.mem.canWrite (cpu.readReg64 .x2) 8 = true := by
    rw [chunk.cursor, chunk.current]
    unfold Memory.canWrite
    rw [allPerm_eq chunk.immutable.permissions]
    exact entry.stackWrite 120 (by decide)
  have bounds : tableStart.toNat + 32768 < 2 ^ 64 := by
    have physical := entry.mapped s.place.scratch (by simp)
    unfold SupportedExtent at physical
    rw [show tableStart = s.place.scratch.base + 8#64 from rfl, BitVec.toNat_add]
    change (s.place.scratch.base.toNat + 8) % 2 ^ 64 + 32768 < 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨(chunk.immutable.callee_images images).block, chunk.running, chunk.pc, ?_, ?_, ?_,
      cursorWrite, ?_, ?_, ?_, by simpa only [chunk.table] using bounds, ?_, ?_, ?_, ?_, ?_⟩
  · rw [chunk.span]
    exact chunk.stack 96 (by decide)
  · rw [chunk.span, BitVec.add_assoc]
    exact chunk.stack 104 (by decide)
  · rw [chunk.cursor]
    exact chunk.stack 120 (by decide)
  · intro j bj site lane laneFits
    have siteFits : site.val < 206 := site.isLt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, chunk.cursor, chunk.current, BitVec.add_assoc (stackFloor s.cpu)]
    change _ ≠ stackFloor s.cpu + (BitVec.ofNat 64 120 + BitVec.ofNat 64 j)
    rw [← BitVec.ofNat_add]
    exact entry.frame_borrowed (r := blockRegion s.place) (by simp [borrowed, executable])
      (localOffset := 120 + j) (foreignOffset := 4 * site.val + lane) (by omega) (by change _ < 824; omega)
  · intro i hi j hj
    rw [chunk.count] at hj
    rw [chunk.initialOut, chunk.cursor, chunk.current, BitVec.add_assoc, ← BitVec.ofNat_add,
      BitVec.add_assoc (stackFloor s.cpu)]
    change _ ≠ stackFloor s.cpu + (BitVec.ofNat 64 120 + BitVec.ofNat 64 i)
    rw [← BitVec.ofNat_add]
    exact Ne.symm (disjointOffsets (entry.region_valid (frameRegion s) (by simp))
      (entry.region_valid s.place.scratch (by simp)) (entry.stackSeparate s.place.scratch (by simp))
      (i := 120 + i) (j := blockOffset + preambleLength + j) (by change 120 + i < 128; omega) (by omega))
  · rw [chunk.count]
    exact chunk.maximum
  · rw [chunk.source, chunk.count, chunk.table]
    constructor
    · intro offset bytes span
      unfold sourceOffset
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (chunk.immutable.source entry).read_span (position + offset) bytes (by omega)
    · intro offset bytes span
      rw [BitVec.add_assoc s.place.scratch.base]
      change cpu.mem.allPerm _ (s.place.scratch.base + (BitVec.ofNat 64 8 + BitVec.ofNat 64 offset)) bytes = true
      rw [← BitVec.ofNat_add]
      exact allPerm_slice read (8 + offset) bytes (by omega)
    · intro offset bytes span
      rw [BitVec.add_assoc s.place.scratch.base]
      change cpu.mem.canWrite (s.place.scratch.base + (BitVec.ofNat 64 8 + BitVec.ofNat 64 offset)) bytes = true
      rw [← BitVec.ofNat_add]
      exact canWrite_slice write (8 + offset) bytes (by omega)
    · intro offset span
      rw [BitVec.add_assoc s.place.scratch.base]
      change OutsideCode _ (s.place.scratch.base + (BitVec.ofNat 64 8 + BitVec.ofNat 64 offset))
      rw [← BitVec.ofNat_add]
      exact entry.scratch_away_from_block (8 + offset) (by omega)
    · intro i within j tableLane
      rw [sourceOffset, BitVec.add_assoc s.place.source.base, ← BitVec.ofNat_add,
        BitVec.add_assoc s.place.scratch.base]
      change sourceOffset s.place (position + i) ≠ s.place.scratch.base + (BitVec.ofNat 64 8 + BitVec.ofNat 64 j)
      rw [← BitVec.ofNat_add]
      exact pair_scratch_separated entry (i := position + i) (j := 8 + j) (by omega) (by omega)
  · rw [chunk.initialOut, chunk.count]
    constructor
    · intro offset bytes span
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact canWrite_slice write (blockOffset + preambleLength + offset) bytes (by omega)
    · intro offset span
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.scratch_away_from_block (blockOffset + preambleLength + offset) (by omega)
  · intro i hi j hj
    rw [chunk.count] at hi hj
    rw [chunk.source, chunk.initialOut, sourceOffset, BitVec.add_assoc, ← BitVec.ofNat_add,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    exact pair_scratch_separated entry (i := position + i) (j := blockOffset + preambleLength + j) (by omega) (by omega)
  · intro i hi j hj
    rw [chunk.count] at hj
    rw [chunk.table, chunk.initialOut, BitVec.add_assoc s.place.scratch.base]
    change s.place.scratch.base + (BitVec.ofNat 64 8 + BitVec.ofNat 64 i) ≠ _
    rw [← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    intro same
    have values := congrArg BitVec.toNat ((BitVec.add_right_inj s.place.scratch.base).mp same)
    have small := entry.mapped s.place.scratch (by simp)
    unfold SupportedExtent at small
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at values
    simp only [blockOffset, tableBytes] at values
    omega
  · intro site same
    have h : site.val < 206 := site.isLt
    rw [chunk.link, blockBase, BitVec.sub_eq_add_neg, BitVec.add_assoc] at same
    have x := (BitVec.add_right_inj s.place.code).mp same
    have exactOffset : BitVec.ofNat 64 (4 * site.val) = 1820#64 := by bv_omega
    have natural := congrArg BitVec.toNat exactOffset
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at natural
    change 4 * site.val = 1820 at natural
    omega

end Snappy.FrameCompress.ARM64
