import SnappyProofs.FrameUncompress.ARM64ChecksumChunk
import SnappyProofs.FrameUncompress.ARM64Finish
import SnappyProofs.FrameUncompress.ARM64LiveMemory

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (Region containsOffset)
open Snappy.UncompressBlock.ARM64 (ByteView)

set_option maxRecDepth 23000
set_option maxHeartbeats 6500000

theorem liveFrameBase {origin : Invocation} {s : State} (entry : Entry origin) (frame : FrameReady origin s) :
    s.sp = (frameRegion origin).base := by
  rw [frame.frame]
  change origin.cpu.sp - 144#64 = origin.stack - 144#64
  rw [entry.initialSP]

private theorem nativeFrameEnd {origin : Invocation} (entry : Entry origin) :
    EndRepresentable (frameRegion origin) := by
  change (frameRegion origin).base.toNat + 144 < 2 ^ 64
  rw [initialFrameNat entry]
  have room := entry.spRoom
  have finite := origin.stack.isLt
  omega

theorem crcPayloadFromRead {mem : Memory} {base : Addr} {bytes : List UInt8}
    (input : ∀ i (within : i < bytes.length), mem.canRead (base + BitVec.ofNat 64 i) 1 = true ∧
      mem.read8 (base + BitVec.ofNat 64 i) = (bytes[i]'within).toBitVec) :
    Snappy.Crc32c.ARM64.Payload mem base bytes := by
  induction bytes generalizing base with
  | nil => trivial
  | cons head tail next =>
    have first := input 0 (by simp)
    have rest : Snappy.Crc32c.ARM64.Payload mem (base + 1#64) tail := by
      apply next
      intro i within
      have h := input (i + 1) (by simp only [List.length_cons]; omega)
      change mem.canRead (base + BitVec.ofNat 64 (i + 1)) 1 = true ∧
        mem.read8 (base + BitVec.ofNat 64 (i + 1)) = (tail[i]'within).toBitVec at h
      rw [Nat.add_comm i 1, BitVec.ofNat_add, ← BitVec.add_assoc] at h
      exact h
    have ready : mem.canRead base 1 = true ∧ mem.read8 base = head.toBitVec := by
      simpa only [List.getElem_cons_zero, BitVec.add_zero] using first
    exact ⟨ready.1, ready.2, rest⟩

structure ChecksumSlice (origin : Invocation) (s : State) (offset : Nat) (chunk : ByteArray) : Prop where
  frame : FrameReady origin s
  memory : MemoryFrame origin s.mem
  address : s.mem.read64 (s.sp + 112#64) = origin.output + BitVec.ofNat 64 offset
  length : (s.mem.read64 (s.sp + 120#64)).toNat = chunk.size
  bounds : offset + chunk.size ≤ (outputRegion origin).size
  bytes : ByteView s.mem (origin.output + BitVec.ofNat 64 offset) chunk

private theorem rawCRCAddr {r : Region} (valid : r.valid) {ptr : Addr}
    (h : Snappy.Crc32c.ARM64.Region r.base r.size ptr) : r.contains ⟨ptr, 1⟩ := by
  obtain ⟨i, fits, rfl⟩ := h
  exact containsOffset valid (by omega) (by decide)

theorem codeFrameSeparate {origin : Invocation} (entry : Entry origin) {r : Region}
    (valid : r ∈ codeRegions origin ++ borrowedRegions origin) :
    (frameRegion origin).disjoint r :=
  entry.writesSeparate _ (by simp [mutableRegions]) r valid

theorem fromChecksumSlice {origin : Invocation} {s : State} {offset : Nat} {chunk : ByteArray}
    (entry : Entry origin) (ready : ChecksumSlice origin s offset chunk) :
    ChecksumGrants origin.code s chunk := by
  let frame := frameRegion origin
  let destination := slice frame 96 8
  let descriptor := slice frame 112 16
  let output := outputRegion origin
  let segment := slice output offset chunk.size
  let code := checksumRegion origin
  let table := tableRegion origin
  have sp := liveFrameBase entry ready.frame
  have frameEnd := nativeFrameEnd entry
  have frameValid := entry.valid frame (by simp [frame, mutableRegions])
  have codeValid := entry.valid code (by simp [code, codeRegions])
  have tableValid := entry.valid table (by simp [table, borrowedRegions])
  have destEnd : EndRepresentable destination := sliceEnd frameEnd (by change 104 ≤ 144; decide)
  have descEnd : EndRepresentable descriptor := sliceEnd frameEnd (by change 128 ≤ 144; decide)
  have outEnd : EndRepresentable segment := sliceEnd entry.outputEnd ready.bounds
  have descBase : descriptor.base = s.sp + 112#64 := by
    change frame.base + 112#64 = s.sp + 112#64
    rw [sp]
  have destBase : destination.base = s.sp + 96#64 := by
    change frame.base + 96#64 = s.sp + 96#64
    rw [sp]
  have outBase : segment.base = s.mem.read64 (s.sp + 112#64) := ready.address.symm
  have readFrame := ready.memory.readGrant entry (region := frame) (by simp [frame])
  have writeFrame := ready.memory.writeGrant entry (region := frame) (by simp [frame, mutableRegions])
  have onStack (i width : Nat) (positive : 0 < width) (within : i + width ≤ 144) :
      frame.contains ⟨s.sp + BitVec.ofNat 64 i, width⟩ := by
    rw [sp]
    exact frameWindow entry within positive
  have outputFrame : frame.disjoint output := by
    have pair := entry.mutableSeparate
    change [frame, output, consumedRegion origin].Pairwise Region.disjoint at pair
    exact (List.pairwise_cons.mp pair).1 _ (by simp)
  have checksumFrame : frame.disjoint code := codeFrameSeparate entry (by simp [code, codeRegions])
  have tableFrame : frame.disjoint table := codeFrameSeparate entry (by simp [table, borrowedRegions])
  have spots (j : Nat) (valid : j < 8) : frame.contains ⟨s.sp + 96#64 + BitVec.ofNat 64 j, 1⟩ :=
    regionLane frameValid (onStack 96 8 (by decide) (by decide)) valid
  have inNativeCode (i lane : Nat) (site : i < 20) (inside : lane < 4) :
      code.contains ⟨crcBase origin.code + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 lane, 1⟩ := by
    have point := containsOffset codeValid (i := 4 * i + lane) (width := 1)
      (by change 4 * i + lane + 1 ≤ 80; omega) (by decide)
    simpa only [code, checksumRegion, BitVec.ofNat_add, BitVec.add_assoc] using point
  have inTable (i lane : Nat) (site : i < 256) (inside : lane < 4) :
      table.contains ⟨crcBase origin.code + BitVec.ofNat 64 (Snappy.Crc32c.ARM64.tableOffset + 4 * i) +
        BitVec.ofNat 64 lane, 1⟩ := by
    have point := containsOffset tableValid (i := 4 * i + lane) (width := 1)
      (by change 4 * i + lane + 1 ≤ 1024; omega) (by decide)
    simpa only [table, tableRegion, BitVec.ofNat_add, BitVec.add_assoc] using point
  have codeApart : Snappy.Crc32c.ARM64.CodeOutputDisjoint (crcBase origin.code) (s.sp + 96#64) := by
    intro i lane inside j finite eq
    exact regionPointDisjoint checksumFrame (spots j finite) (eq ▸ inNativeCode i lane i.isLt inside)
  have tableApart : Snappy.Crc32c.ARM64.TableOutputDisjoint (crcBase origin.code) (s.sp + 96#64) := by
    intro i lane inside j finite eq
    exact regionPointDisjoint tableFrame (spots j finite) (eq ▸ inTable i lane i.isLt inside)
  have readOutput := ready.memory.readGrant entry (region := output) (by simp [output])
  have inputBytes : Snappy.Crc32c.ARM64.Payload s.mem (s.mem.read64 (s.sp + 112#64)) chunk.data.toList := by
    apply crcPayloadFromRead
    intro i within
    have size : chunk.data.toList.length = chunk.size := Array.length_toList
    have inside : i < chunk.size := by omega
    have whereByte := containsOffset (Nat.le_of_lt outEnd) (i := i) (width := 1)
      (by change i + 1 ≤ chunk.size; omega) (by decide)
    rw [outBase] at whereByte
    have owned := sliceContains entry.outputEnd ready.bounds whereByte
    refine ⟨readOutput _ _ (by decide) owned, ?_⟩
    rw [ready.address]
    exact ready.bytes i inside
  have sizeBound : (s.mem.read64 (s.sp + 112#64)).toNat + chunk.size < 2 ^ 64 := by
    rw [← outBase]
    exact outEnd
  have typed := checksumEntry ready.frame.running (MemoryFrame.codes entry ready.memory).checksum
    (readFrame _ _ (by decide) (onStack 112 8 (by decide) (by decide)))
    (readFrame _ _ (by decide) (onStack 120 8 (by decide) (by decide)))
    ready.length sizeBound inputBytes (writeFrame _ _ (by decide) (onStack 96 8 (by decide) (by decide)))
    codeApart tableApart
  have stackApart : StackCodeSeparate origin.code s.sp := by
    rw [sp]
    exact codeApartFromFrame entry
  refine ⟨typed, ?_, ready.frame.aligned, readFrame _ _ (by decide) (onStack 96 4 (by decide) (by decide)),
    readFrame _ _ (by decide) (onStack 128 4 (by decide) (by decide)), stackApart⟩
  let live := checksumState origin.code s
  obtain ⟨srcArg, outArg, _, _, liveMem⟩ := checksumArguments origin.code s
  have srcDesc : Snappy.Crc32c.ARM64.descriptor live = descriptor.base := srcArg.trans descBase.symm
  have dest : Snappy.Crc32c.ARM64.output live = destination.base := outArg.trans destBase.symm
  have input : Snappy.Crc32c.ARM64.cursor live = segment.base := by
    change live.mem.read64 (live.readReg64 .x0) = segment.base
    rw [liveMem, srcArg]
    exact outBase.symm
  have extent : (Snappy.Crc32c.ARM64.count live).toNat = chunk.size := typed.extent.symm
  have destDescSeparate : destination.disjoint descriptor := by
    right
    right
    left
    change (frame.base + BitVec.ofNat 64 96).toNat + 8 ≤ (frame.base + BitVec.ofNat 64 112).toNat
    rw [sliceAddress frameEnd (offset := 96) (by change 96 ≤ 144; decide),
      sliceAddress frameEnd (offset := 112) (by change 112 ≤ 144; decide)]
    omega
  intro ptr inResult elsewhere
  change Snappy.Crc32c.ARM64.Region (Snappy.Crc32c.ARM64.output live) 8 ptr at inResult
  rw [dest] at inResult
  have digest := rawCRCAddr (Nat.le_of_lt destEnd) (r := destination) inResult
  have insideFrame := sliceContains frameEnd (by change 104 ≤ 144; decide) digest
  rcases elsewhere with onCode | onTable | onDesc | onBytes
  · exact regionPointDisjoint checksumFrame insideFrame (rawCRCAddr codeValid onCode)
  · exact regionPointDisjoint tableFrame insideFrame (rawCRCAddr tableValid onTable)
  · change Snappy.Crc32c.ARM64.Region (Snappy.Crc32c.ARM64.descriptor live) 16 ptr at onDesc
    rw [srcDesc] at onDesc
    exact regionPointDisjoint destDescSeparate digest (rawCRCAddr (Nat.le_of_lt descEnd) onDesc)
  · change Snappy.Crc32c.ARM64.Region (Snappy.Crc32c.ARM64.cursor live)
      (Snappy.Crc32c.ARM64.count live).toNat ptr at onBytes
    rw [input, extent] at onBytes
    exact regionPointDisjoint outputFrame insideFrame
      (sliceContains entry.outputEnd ready.bounds (rawCRCAddr (Nat.le_of_lt outEnd) onBytes))

end Snappy.FrameUncompress.ARM64
