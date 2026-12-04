import SnappyProofs.FrameUncompress.ARM64RawCopy
import SnappyProofs.FrameUncompress.ARM64LiveMemory
import SnappyProofs.FrameUncompress.ARM64WrapperTrace

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (Region containsOffset)
open Snappy.UncompressBlock.ARM64 (Access ByteView StoresAt)

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

structure ChunkSlices (origin : Invocation) (s : State) (source target : Nat) : Prop where
  input : s.readReg64 .x12 = origin.data + BitVec.ofNat 64 source
  output : s.readReg64 .x9 = origin.output + BitVec.ofNat 64 target
  sourceFits : source + copyLength s ≤ origin.bytes.size
  targetFits : target + copyLength s ≤ (outputRegion origin).size

theorem rawInputCell {origin : Invocation} {s : State} {source target : Nat}
    (entry : Entry origin) (stable : MemoryFrame origin s.mem) (slices : ChunkSlices origin s source target)
    {i : Nat} (inside : i < copyLength s) :
    s.mem.read8 (copySource s i) =
      (origin.bytes[source + i]'(by have := slices.sourceFits; omega)).toBitVec := by
  have fits := slices.sourceFits
  have original := entry.stream (source + i) (by omega)
  have location := containsOffset (entry.valid (dataRegion origin) (by simp [borrowedRegions]))
    (i := source + i) (width := 1) (by change source + i + 1 ≤ origin.bytes.size; omega) (by decide)
  have stableByte := stable.borrowed entry (region := dataRegion origin) (by simp [borrowedRegions]) location
  rw [copySource, slices.input, BitVec.add_assoc, ← BitVec.ofNat_add]
  change s.mem.cells (origin.data + BitVec.ofNat 64 (source + i)) =
    origin.cpu.mem.cells (origin.data + BitVec.ofNat 64 (source + i)) at stableByte
  rw [Memory.read8, stableByte]
  exact original

theorem rawGrants {origin : Invocation} {s : State} {source target : Nat}
    (entry : Entry origin) (stable : MemoryFrame origin s.mem) (slices : ChunkSlices origin s source target) :
    CopyGrants origin.code s := by
  have read := stable.readGrant entry (region := dataRegion origin) (by simp [borrowedRegions])
  have write := stable.writeGrant entry (region := outputRegion origin) (by simp [mutableRegions])
  have inputValid := entry.valid (dataRegion origin) (by simp [borrowedRegions])
  have outputValid := entry.valid (outputRegion origin) (by simp [mutableRegions])
  have srcPos (i : Nat) : copySource s i = origin.data + BitVec.ofNat 64 (source + i) := by
    rw [copySource, slices.input, BitVec.ofNat_add, BitVec.add_assoc]
  have dstPos (i : Nat) : copyDestination s i = origin.output + BitVec.ofNat 64 (target + i) := by
    rw [copyDestination, slices.output, BitVec.ofNat_add, BitVec.add_assoc]
  have sourceExtent (i width : Nat) (positive : 0 < width) (fits : i + width ≤ copyLength s) :
      (dataRegion origin).contains ⟨copySource s i, width⟩ := by
    rw [srcPos]
    exact containsOffset inputValid (i := source + i) (by
      change source + i + width ≤ origin.bytes.size
      have := slices.sourceFits
      omega) positive
  have targetExtent (i width : Nat) (positive : 0 < width) (fits : i + width ≤ copyLength s) :
      (outputRegion origin).contains ⟨copyDestination s i, width⟩ := by
    rw [dstPos]
    exact containsOffset outputValid (i := target + i) (by have := slices.targetFits; omega) positive
  have widthPositive (wide : Bool) : 0 < transferBytes wide := by cases wide <;> decide
  refine ⟨fun i wide fits => read _ _ (widthPositive wide) (sourceExtent i _ (widthPositive wide) fits),
    fun i wide fits => write _ _ (widthPositive wide) (targetExtent i _ (widthPositive wide) fits), ?_, ?_⟩
  · intro i hi j hj overlap
    have apart := entry.writesSeparate (outputRegion origin) (by simp [mutableRegions])
      (dataRegion origin) (by simp [borrowedRegions])
    have h := sourceExtent i 1 (by decide) (by omega)
    have d := targetExtent j 1 (by decide) (by omega)
    exact regionPointDisjoint apart d (overlap ▸ h)
  · intro site lane small j hj overlap
    have valid := entry.valid (wrapperRegion origin) (by simp [codeRegions])
    have size := site.isLt
    change site.val < 144 at size
    have siteIn := containsOffset valid (i := 4 * site.val + lane) (width := 1)
      (by change 4 * site.val + lane + 1 ≤ 576; omega) (by decide)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at siteIn
    have codeIn : (wrapperRegion origin).contains ⟨address origin.code site + BitVec.ofNat 64 lane, 1⟩ := siteIn
    have destIn := targetExtent j 1 (by decide) (by omega)
    have apart := entry.writesSeparate (outputRegion origin) (by simp [mutableRegions])
      (wrapperRegion origin) (by simp [codeRegions])
    exact regionPointDisjoint apart destIn (overlap ▸ codeIn)

def rawChunkBytes (s : Invocation) (source length : Nat) : ByteArray :=
  s.bytes.extract source (source + length)

structure RawChunkResult (origin : Invocation) (before final : State) (source : Nat)
    (trace : List Access) : Prop where
  pc : final.pc = origin.code + 368#64
  progress : CopyProgress before final (copyLength before)
  memory : MemoryFrame origin final.mem
  loaded : Loaded origin.code final.mem
  bytes : ByteView final.mem (before.readReg64 .x9) (rawChunkBytes origin source (copyLength before))
  stores : ∀ i < copyLength before, StoresAt trace (copyDestination before i)
  schedule : trace = rawWideTrace origin.code (before.readReg64 .x12) (before.readReg64 .x9) 0 (copyLength before) ++
    sequentialFetch origin.code [70]
  rows : ∃ rows, WrapperSteps origin.code rows before final ∧ trace = NativeTrace rows

theorem replayRawPayload {origin : Invocation} {s : State} {source target : Nat}
    (entry : Entry origin) (memory : MemoryFrame origin s.mem) (slices : ChunkSlices origin s source target)
    (running : s.status = .Running) (pc : s.pc = origin.code + 236#64) :
    ∃ final count trace, ActualPath origin count trace s final ∧ count ≤ 6 * copyLength s + 4 ∧
      RawChunkResult origin s final source trace := by
  have loaded := (MemoryFrame.codes entry memory).wrapper
  obtain ⟨final, rows, path, bound, exit, stillLoaded, progress, written, scheduled⟩ :=
    copyRawChunk (rawGrants entry memory slices) running loaded pc
  have targetValid := entry.valid (outputRegion origin) (by simp [mutableRegions])
  have preserves : MemoryFrame origin final.mem := by
    refine ⟨?_, fun a => (progress.permissions a).trans (memory.permissions a),
      fun a n permission => progress.readable a n (memory.readable a n permission)⟩
    intro a foreign
    refine (progress.outside a ?_).trans (memory.cells a foreign)
    intro i inside equal
    have position : copyDestination s i = origin.output + BitVec.ofNat 64 (target + i) := by
      rw [copyDestination, slices.output, BitVec.ofNat_add, BitVec.add_assoc]
    have slot := containsOffset targetValid (i := target + i) (width := 1) (by have := slices.targetFits; omega) (by decide)
    change (outputRegion origin).contains ⟨origin.output + BitVec.ofNat 64 (target + i), 1⟩ at slot
    rw [← position] at slot
    exact foreign ⟨outputRegion origin, by simp [mutableRegions], equal.symm ▸ slot⟩
  have size : (rawChunkBytes origin source (copyLength s)).size = copyLength s := by
    have fits := slices.sourceFits
    simp only [rawChunkBytes, ByteArray.size_extract]
    omega
  refine ⟨_, rows.length, _, wrapperNativePath entry path, bound, exit, progress, preserves, stillLoaded, ?_,
    written, scheduled, ⟨rows, path, rfl⟩⟩
  intro i inside
  have fit := slices.sourceFits
  have prior : i < copyLength s := by rwa [size] at inside
  have byte := (progress.output i prior).trans (rawInputCell entry memory slices prior)
  simpa only [copyDestination, rawChunkBytes, ByteArray.getElem_extract] using byte

end Snappy.FrameUncompress.ARM64
