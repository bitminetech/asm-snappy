import SnappyProofs.FrameUncompress.ARM64DataView
import SnappyProofs.FrameUncompress.ARM64ChecksumGrants
import SnappyProofs.FrameUncompress.ARM64RawChunk
import SnappyProofs.FrameUncompress.ARM64LoopInvariant

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.ReadLength.ARM64 (containsOffset)
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 24500
set_option maxHeartbeats 7500000

structure RawReady (origin : Invocation) (s : State) (used : Nat) (out : ByteArray) (size : Nat) : Prop where
  ready : LoopReady origin (s.setPC (origin.code + 88#64)) used out
  pc : s.pc = origin.code + 228#64
  bodySize : (s.readReg64 .x28).toNat = size
  payload : s.readReg64 .x12 = origin.data + BitVec.ofNat 64 (used + 8)
  payloadSize : (s.readReg64 .x14).toNat = size - 4
  inSource : used + 4 + size ≤ origin.bytes.size
  inOutput : out.size + (size - 4) ≤ origin.length
  hasChecksum : 4 ≤ size

private theorem frameWords {origin : Invocation} {s : State} (entry : Entry origin)
    (ready : FrameReady origin s) (memory : MemoryFrame origin s.mem) :
    StackWritable s.mem s.sp ∧ StackCodeSeparate origin.code s.sp := by
  have stack := liveFrameBase entry ready
  have grant := memory.writeGrant entry (region := frameRegion origin) (by simp [mutableRegions])
  refine ⟨?_, ?_⟩
  · intro i fits
    rw [stack]
    exact grant _ _ (by decide) (frameWindow entry fits (by decide))
  · rw [stack]
    exact codeApartFromFrame entry

theorem rawSetup {origin : Invocation} {s : State} {used size : Nat} {out : ByteArray}
    (entry : Entry origin) (ready : RawReady origin s used out size) :
    ActualPath origin 2 (NativeTrace (rawSetupRows s)) s (rawCopyReady s) ∧
      (rawCopyReady s).pc = origin.code + 236#64 ∧ MemoryFrame origin (rawCopyReady s).mem ∧
      ChunkSlices origin (rawCopyReady s) (used + 8) (24 + out.size) ∧
      WrapperSteps origin.code (rawSetupRows s) s (rawCopyReady s) := by
  have frame := ready.ready.frame
  have state := ready.ready.memory
  obtain ⟨writable, apart⟩ := frameWords entry frame state
  obtain ⟨setup, _⟩ := prepareRawCopy (s := s) frame.image frame.running ready.pc
    frame.aligned writable apart
  obtain ⟨_, _, ptr, source, length⟩ := rawDescriptorValues s
  have dst : (rawCopyReady s).readReg64 .x9 = origin.output + BitVec.ofNat 64 (24 + out.size) := by
    have data : s.readReg64 .x27 = origin.output + 24#64 := ready.ready.outputData
    have size : (s.readReg64 .x25).toNat = out.size := ready.ready.produced
    have finite : out.size < 2 ^ 64 := by rw [← size]; exact (s.readReg64 .x25).isLt
    have written : s.readReg64 .x25 = BitVec.ofNat 64 out.size := by
      apply BitVec.eq_of_toNat_eq
      rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt finite]
    rw [ptr, data, written, BitVec.ofNat_add, BitVec.add_assoc]
  have stack : s.sp = (frameRegion origin).base :=
    liveFrameBase (s := s.setPC (origin.code + 88#64)) entry frame
  have slot0 : (frameRegion origin).contains ⟨s.sp + 112#64, 8⟩ := by
    rw [stack]
    exact frameWindow entry (offset := 112) (by decide) (by decide)
  have slot1 : (frameRegion origin).contains ⟨s.sp + 120#64, 8⟩ := by
    rw [stack]
    exact frameWindow entry (offset := 120) (by decide) (by decide)
  have memory : MemoryFrame origin (rawCopyReady s).mem := by
    rw [rawDescriptorMemory]
    exact (state.writeWord entry (by simp [mutableRegions]) slot0 _).writeWord entry (by simp [mutableRegions]) slot1 _
  have pc : (rawCopyReady s).pc = origin.code + 236#64 := by
    simp [rawCopyReady, State.setMem, State.writeReg64, State.advancePC, ready.pc, BitVec.add_assoc]
  have n : copyLength (rawCopyReady s) = size - 4 :=
    (congrArg (fun value : Addr => value.toNat) length).trans ready.payloadSize
  have inputRoom := ready.inSource
  have outputRoom := ready.inOutput
  have capacity := ready.ready.enough
  have checksum := ready.hasChecksum
  refine ⟨wrapperNativePath entry setup, pc, memory, ⟨source.trans ready.payload, dst, ?_, ?_⟩, setup⟩
  · rw [n]
    omega
  · rw [n]
    change 24 + out.size + (size - 4) ≤ max 8 origin.capacity
    omega

end Snappy.FrameUncompress.ARM64
