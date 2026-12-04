import SnappyProofs.FrameUncompress.ARM64Publish
import SnappyProofs.FrameUncompress.ARM64LiveMemory

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.ReadLength.ARM64 (Region containsOffset)
open Snappy.GetUncompressedLength.ARM64 (savePair)

set_option maxRecDepth 23000
set_option maxHeartbeats 5000000

def publishedMemory (s : State) : Memory :=
  let consumed := s.mem.write64 (s.readReg64 .x23) (s.readReg64 .x24)
  let descriptor := consumed.write64 (s.readReg64 .x22 + 8#64) 24#64
  descriptor.write64 (s.readReg64 .x22 + 16#64) (s.readReg64 .x21)

theorem publishMemory (base : Addr) (s : State) : (published base s).mem = publishedMemory s := by
  simp [published, descriptorStored, offsetReady, consumedStored, publishedMemory, savePair, State.setMem,
    State.advancePC, State.writeReg64, State.setPC, State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc]

theorem disjointWordReads {read write : Region} {dest src : Addr} (apart : read.disjoint write)
    (readValid : read.valid) (writeValid : write.valid)
    (readSlot : read.contains ⟨src, 8⟩) (writeSlot : write.contains ⟨dest, 8⟩)
    (mem : Memory) (value : Addr) :
    (mem.write64 dest value).read64 src = mem.read64 src := by
  apply write64_read64_outside
  intro i a j b aliasing
  have onRead := regionLane readValid readSlot a
  have onWrite := regionLane writeValid writeSlot b
  exact regionPointDisjoint apart onRead (aliasing.symm ▸ onWrite)

structure HeaderValues (out consumed : Addr) (s : State) : Prop where
  output : s.readReg64 .x22 = out
  reported : s.readReg64 .x23 = consumed

theorem publishedWords {origin : Invocation} {s : State} (entry : Entry origin)
    (layout : HeaderValues origin.output origin.consumed s)
    (capacity : 24 ≤ origin.capacity) :
    (published origin.code s).mem.read64 origin.output = s.mem.read64 origin.output ∧
    (published origin.code s).mem.read64 origin.consumed = s.readReg64 .x24 ∧
    (published origin.code s).mem.read64 (origin.output + 8#64) = 24#64 ∧
    (published origin.code s).mem.read64 (origin.output + 16#64) = s.readReg64 .x21 := by
  let out := outputRegion origin
  let reported := consumedRegion origin
  have outputValid := entry.valid out (by simp [out, mutableRegions])
  have reportedValid := entry.valid reported (by simp [reported, mutableRegions])
  have separated := entry.mutableSeparate
  change [frameRegion origin, out, reported].Pairwise Region.disjoint at separated
  have apart : out.disjoint reported := (List.pairwise_cons.mp (List.pairwise_cons.mp separated).2).1 _ (by simp)
  have before : out.contains ⟨origin.output, 8⟩ := by
    change origin.output.toNat ≤ origin.output.toNat ∧
      origin.output.toNat + 8 ≤ origin.output.toNat + max 8 origin.capacity
    exact ⟨Nat.le_refl _, by omega⟩
  have after0 : out.contains ⟨origin.output + 8#64, 8⟩ :=
    containsOffset outputValid (i := 8) (by change 16 ≤ max 8 origin.capacity; omega) (by decide)
  have after1 : out.contains ⟨origin.output + 16#64, 8⟩ :=
    containsOffset outputValid (i := 16) (by change 24 ≤ max 8 origin.capacity; omega) (by decide)
  have other : reported.contains ⟨origin.consumed, 8⟩ := ⟨Nat.le_refl _, Nat.le_refl _⟩
  let first := s.mem.write64 origin.consumed (s.readReg64 .x24)
  let second := first.write64 (origin.output + 8#64) 24#64
  let third := second.write64 (origin.output + 16#64) (s.readReg64 .x21)
  have memory : (published origin.code s).mem = third := by
    rw [publishMemory, publishedMemory, layout.output, layout.reported]
  have sizeFirst : first.read64 origin.output = s.mem.read64 origin.output :=
    disjointWordReads apart outputValid reportedValid before other _ _
  have sizeSecond : second.read64 origin.output = first.read64 origin.output := by
    have h := write64_read64_slot first origin.output 24#64 0 8 (by decide) (by decide) (by decide) (by decide)
    change second.read64 (origin.output + 0#64) = first.read64 (origin.output + 0#64) at h
    simpa only [BitVec.add_zero] using h
  have sizeThird : third.read64 origin.output = second.read64 origin.output := by
    have h := write64_read64_slot second origin.output (s.readReg64 .x21) 0 16
      (by decide) (by decide) (by decide) (by decide)
    change third.read64 (origin.output + 0#64) = second.read64 (origin.output + 0#64) at h
    simpa only [BitVec.add_zero] using h
  have other0 : second.read64 origin.consumed = first.read64 origin.consumed :=
    disjointWordReads (separateSymmetric apart) reportedValid outputValid other after0 _ _
  have other1 : third.read64 origin.consumed = second.read64 origin.consumed :=
    disjointWordReads (separateSymmetric apart) reportedValid outputValid other after1 _ _
  have offset : third.read64 (origin.output + 8#64) = second.read64 (origin.output + 8#64) :=
    write64_read64_slot second origin.output (s.readReg64 .x21) 8 16 (by decide) (by decide) (by decide) (by decide)
  rw [memory]
  exact ⟨sizeThird.trans (sizeSecond.trans sizeFirst),
    other1.trans (other0.trans (write64_read64_same _ _ _)),
    offset.trans (write64_read64_same _ _ _), write64_read64_same _ _ _⟩

end Snappy.FrameUncompress.ARM64
