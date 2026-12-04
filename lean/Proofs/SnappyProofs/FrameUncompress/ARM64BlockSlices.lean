import SnappyProofs.FrameUncompress.ARM64BlockInvoke
import SnappyProofs.FrameUncompress.ARM64OutputSlice

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.ReadLength.ARM64 (Region containsOffset)

set_option maxRecDepth 24500
set_option maxHeartbeats 7300000

structure BlockSlices (origin : Invocation) (s : State) (source length previous produced : Nat) : Prop where
  frame : FrameReady origin s
  memory : MemoryFrame origin s.mem
  sourcePointer : elementAddress s = origin.data + BitVec.ofNat 64 source
  sourceSize : (elementCount s).toNat = length
  destination : chunkOutput s = origin.output + BitVec.ofNat 64 (24 + previous)
  destinationSize : (s.readReg64 .x4).toNat = produced
  sourceRoom : source + length ≤ origin.bytes.size
  destinationRoom : 24 + previous + produced ≤ (outputRegion origin).size

theorem blockGrantsFromSlices {origin : Invocation} {s : State} {source length previous produced : Nat}
    (entry : Entry origin) (setup : BlockSlices origin s source length previous produced) : BlockGrants origin.code s := by
  let frame := frameRegion origin
  let input := slice (dataRegion origin) source length
  let output := outputSuffix origin previous produced
  let code := blockRegion origin
  have stack := liveFrameBase entry setup.frame
  have frameEq : nativeFrame s = frame := by unfold nativeFrame; rw [stack]; rfl
  have inputEq : blockSource s = input := by
    unfold blockSource
    rw [setup.sourcePointer, setup.sourceSize]
    rfl
  have outputEq : blockDestination s = output := by
    unfold blockDestination
    rw [setup.destination, setup.destinationSize]
    rfl
  have codeEq : blockImage origin.code = code := rfl
  have inputEnd := sliceEnd entry.dataEnd setup.sourceRoom
  have outputEnd := sliceEnd entry.outputEnd setup.destinationRoom
  have frameValid := entry.valid frame (by simp [frame, mutableRegions])
  have codeValid := entry.valid code (by simp [code, codeRegions])
  have frameCode : frame.disjoint code := codeFrameSeparate entry (by simp [code, codeRegions])
  have frameInput : frame.disjoint (dataRegion origin) := codeFrameSeparate entry (by simp [borrowedRegions])
  have outputCode := entry.writesSeparate (outputRegion origin) (by simp [mutableRegions]) code (by simp [code, codeRegions])
  have outputInput := entry.writesSeparate (outputRegion origin) (by simp [mutableRegions])
    (dataRegion origin) (by simp [borrowedRegions])
  have sourceRead : s.mem.canRead (elementAddress s) (elementCount s).toNat = true := by
    rw [setup.sourcePointer, setup.sourceSize]
    cases length with
    | zero => rfl
    | succ n =>
      apply setup.memory.readGrant entry (region := dataRegion origin) (by simp [borrowedRegions]) _ _ (by omega)
      apply containsOffset (entry.valid _ (by simp [borrowedRegions])) setup.sourceRoom (by omega)
  have outOwns : (outputRegion origin).contains ⟨chunkOutput s, (s.readReg64 .x4).toNat⟩ := by
    rw [setup.destination, setup.destinationSize]
    change (outputRegion origin).contains ⟨output.base, output.size⟩
    exact sliceContains entry.outputEnd setup.destinationRoom ⟨Nat.le_refl _, Nat.le_refl _⟩
  have outRead : s.mem.allPerm (·.r) (chunkOutput s) (s.readReg64 .x4).toNat = true := by
    cases h : (s.readReg64 .x4).toNat with
    | zero => rfl
    | succ n =>
      have r := setup.memory.readGrant entry (region := outputRegion origin) (by simp) _ _ (by omega : 0 < (s.readReg64 .x4).toNat) outOwns
      have yes := (Bool.and_eq_true_iff.mp r).1
      simpa only [h] using yes
  have outWrite : s.mem.canWrite (chunkOutput s) (s.readReg64 .x4).toNat = true := by
    cases h : (s.readReg64 .x4).toNat with
    | zero => rfl
    | succ n =>
      have yes := setup.memory.writeGrant entry (region := outputRegion origin) (by simp [mutableRegions]) _ _
        (by omega : 0 < (s.readReg64 .x4).toNat) outOwns
      simpa only [h] using yes
  have aligned : s.sp.toNat % 16 = 0 := by
    rw [stack, initialFrameNat entry]
    have := entry.spAligned
    have := entry.spRoom
    omega
  have returnPC : ¬code.contains ⟨origin.code + 364#64, 1⟩ := by
    intro alias
    have valid := entry.valid (wrapperRegion origin) (by simp [codeRegions])
    have link := containsOffset valid (i := 364) (width := 1) (by change 365 ≤ 576; decide) (by decide)
    have all := entry.codeSeparate
    change [wrapperRegion origin, readerRegion origin, blockRegion origin, checksumRegion origin].Pairwise Region.disjoint at all
    have separate : (wrapperRegion origin).disjoint code := (List.pairwise_cons.mp all).1 _ (by simp [code])
    exact regionPointDisjoint separate link alias
  refine ⟨frameEq ▸ frameValid, codeEq ▸ codeValid, (setup.memory.codes entry).block,
    outputEq ▸ outputEnd, inputEq ▸ inputEnd, aligned, ?_, ?_, ?_, ?_, ?_, codeEq ▸ returnPC,
    ?_, sourceRead, outRead, outWrite⟩
  · rwa [frameEq, codeEq]
  · rw [frameEq, inputEq]
    exact separateSymmetric (sliceSeparate entry.dataEnd setup.sourceRoom (separateSymmetric frameInput))
  · rw [outputEq, frameEq]
    exact sliceSeparate entry.outputEnd setup.destinationRoom (separateSymmetric (frameOutsideOutput entry))
  · rw [outputEq, codeEq]
    exact sliceSeparate entry.outputEnd setup.destinationRoom outputCode
  · rw [outputEq, inputEq]
    apply sliceSeparate entry.outputEnd setup.destinationRoom
    exact separateSymmetric (sliceSeparate entry.dataEnd setup.sourceRoom (separateSymmetric outputInput))
  · rw [frameEq]
    exact setup.memory.readGrant entry (region := frame) (by simp [frame])

end Snappy.FrameUncompress.ARM64
