import SnappyProofs.FrameUncompress.ARM64ReaderInvoke
import SnappyProofs.FrameUncompress.ARM64ChecksumGrants

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (Region containsOffset)

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

def readChunkBytes (origin : Invocation) (position length : Nat) : List UInt8 :=
  (origin.bytes.data.toList.drop position).take length

structure ReaderSlice (origin : Invocation) (s : State) (position : Nat) : Prop where
  frame : FrameReady origin s
  memory : MemoryFrame origin s.mem
  address : s.readReg64 .x12 = origin.data + BitVec.ofNat 64 position
  holds : position + (s.readReg64 .x14).toNat ≤ origin.bytes.size

theorem dataSliceSize {origin : Invocation} {pos len : Nat} (fits : pos + len ≤ origin.bytes.size) :
    (readChunkBytes origin pos len).length = len := by
  simp only [readChunkBytes, List.length_take, List.length_drop, Array.length_toList, ByteArray.size_data]
  rw [Nat.min_eq_left (by omega)]

theorem readerGrantsOfSlice {origin : Invocation} {s : State} {pos : Nat}
    (entry : Entry origin) (range : ReaderSlice origin s pos) :
    ReaderGrants origin.code s (readChunkBytes origin pos (s.readReg64 .x14).toNat) := by
  let len := (s.readReg64 .x14).toNat
  let bytes := readChunkBytes origin pos len
  let payload := slice (dataRegion origin) pos len
  have size : bytes.length = len := dataSliceSize range.holds
  have stack := liveFrameBase entry range.frame
  have frameValid := entry.valid (frameRegion origin) (by simp [mutableRegions])
  have regionValid : payload.valid := Nat.le_of_lt (sliceEnd entry.dataEnd range.holds)
  have aligned : s.sp.toNat % 16 = 0 := by
    rw [stack, initialFrameNat entry]
    have original := entry.spAligned
    have room := entry.spRoom
    omega
  have codeValid := entry.valid (readerRegion origin) (by simp [codeRegions])
  have codeSeparate := codeFrameSeparate entry (r := readerRegion origin) (by simp [codeRegions])
  have bytesSeparate := codeFrameSeparate entry (r := dataRegion origin) (by simp [borrowedRegions])
  have payloadSeparate : (frameRegion origin).disjoint payload :=
    separateSymmetric (sliceSeparate entry.dataEnd range.holds (separateSymmetric bytesSeparate))
  have readFrame := range.memory.readGrant entry (region := frameRegion origin) (by simp)
  have writeFrame := range.memory.writeGrant entry (region := frameRegion origin) (by simp [mutableRegions])
  have sourceRead := range.memory.readGrant entry (region := dataRegion origin) (by simp [borrowedRegions])
  have sourceValid := entry.valid (dataRegion origin) (by simp [borrowedRegions])
  have payloadEq : (⟨s.readReg64 .x12, bytes.length⟩ : Snappy.ReadLength.ARM64.Region) = payload := by
    rw [range.address, size]
    rfl
  have stackEq : (⟨s.sp, 144⟩ : Snappy.ReadLength.ARM64.Region) = frameRegion origin := by
    rw [stack]
    rfl
  refine ⟨codeValid, ?_, ?_, (MemoryFrame.codes entry range.memory).reader, ?_, ?_, aligned, ?_, ?_, size.symm, ?_⟩
  · change (⟨s.sp, 144⟩ : Region).valid
    rw [stackEq]
    exact frameValid
  · change (⟨s.readReg64 .x12, bytes.length⟩ : Region).valid
    rw [payloadEq]
    exact regionValid
  · change (⟨s.sp, 144⟩ : Region).disjoint (readerRegion origin)
    rw [stackEq]
    exact codeSeparate
  · change (⟨s.sp, 144⟩ : Region).disjoint ⟨s.readReg64 .x12, bytes.length⟩
    rw [stackEq, payloadEq]
    exact payloadSeparate
  · change ReadGrant s.mem (⟨s.sp, 144⟩ : Region)
    rw [stackEq]
    exact readFrame
  · change WriteGrant s.mem (⟨s.sp, 144⟩ : Region)
    rw [stackEq]
    exact writeFrame
  · intro i b present
    obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp present
    have within : i < len := by rwa [size] at inside
    have fit := range.holds
    have total : pos + i < origin.bytes.size := by omega
    have location := containsOffset sourceValid (i := pos + i) (width := 1)
      (by change pos + i + 1 ≤ origin.bytes.size; omega) (by decide)
    have membership := range.memory.borrowed entry (region := dataRegion origin) (by simp [borrowedRegions]) location
    have live : s.readReg64 .x12 + BitVec.ofNat 64 i = origin.data + BitVec.ofNat 64 (pos + i) := by
      rw [range.address, BitVec.ofNat_add, BitVec.add_assoc]
    change s.mem.canRead (s.readReg64 .x12 + BitVec.ofNat 64 i) 1 = true ∧
      s.mem.read8 (s.readReg64 .x12 + BitVec.ofNat 64 i) = b.toBitVec
    rw [live]
    refine ⟨sourceRead _ _ (by decide) location, ?_⟩
    have selected : origin.bytes[pos + i]'total = b := by
      change bytes[i]'inside = b at value
      change origin.bytes.data[pos + i] = b
      simpa only [bytes, readChunkBytes, List.getElem_take, List.getElem_drop, Array.getElem_toList] using value
    change s.mem.cells (origin.data + BitVec.ofNat 64 (pos + i)) =
      origin.cpu.mem.cells (origin.data + BitVec.ofNat 64 (pos + i)) at membership
    rw [Memory.read8, membership, ← selected]
    exact entry.stream (pos + i) total

end Snappy.FrameUncompress.ARM64
