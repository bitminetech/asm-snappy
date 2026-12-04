import SnappyProofs.FrameUncompress.ARM64DataGuards
import SnappyProofs.FrameUncompress.ARM64ChecksumValue
import SnappyProofs.FrameUncompress.ARM64HeaderPrefix

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyProofs.ARM64Memory
open Snappy.GetUncompressedLength.ARM64 (savePair)

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

structure PreparedData (base : Addr) (before after : State) : Prop where
  pc : after.pc = base + if before.readReg32 .x10 = 0#32 then 284#64 else 212#64
  payload : after.readReg64 .x12 = before.readReg64 .x12 + 4#64
  length : after.readReg64 .x14 = before.readReg64 .x28 - 4#64
  needed : after.readReg64 .x15 = before.readReg64 .x21 - before.readReg64 .x25
  stack : after.sp = before.sp
  memory : after.mem = before.mem.write64 (before.sp + 128#64)
    ((before.mem.read32 (before.readReg64 .x12)).zeroExtend 64)
  live : SameLoopRegisters after before
  size : after.readReg64 .x28 = before.readReg64 .x28
  status : after.status = before.status

theorem preparedData (base : Addr) (s : State) : PreparedData base s (dataPrepared base s) := by
  refine ⟨rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_, rfl⟩
  · simp [dataPrepared, remainingOutput, availablePayload, checksumSaved, checksumLoaded,
      State.setPC, State.setMem, State.advancePC, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write]
  · simp [dataPrepared, remainingOutput, availablePayload, checksumSaved, checksumLoaded,
      State.setPC, State.setMem, State.advancePC, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write]
  · simp [dataPrepared, remainingOutput, availablePayload, checksumSaved, checksumLoaded,
      State.setPC, State.setMem, State.advancePC, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write]
  · simp [dataPrepared, remainingOutput, availablePayload, checksumSaved, checksumLoaded,
      State.setPC, State.setMem, State.advancePC, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write]
  · intro i lo hi
    have avoid12 : i ≠ 12#5 := by intro equal; subst i; contradiction
    have avoid13 : i ≠ 13#5 := by intro equal; subst i; contradiction
    have avoid14 : i ≠ 14#5 := by intro equal; subst i; contradiction
    have avoid15 : i ≠ 15#5 := by intro equal; subst i; contradiction
    simp [loopRegisters, dataPrepared, remainingOutput, availablePayload, checksumSaved, checksumLoaded,
      State.setPC, State.setMem, State.advancePC, State.writeReg64,
      RegFile.write, avoid12, avoid13, avoid14, avoid15]
  · simp [dataPrepared, remainingOutput, availablePayload, checksumSaved, checksumLoaded,
      State.setPC, State.setMem, State.advancePC, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write]

theorem suppliedChecksum (base : Addr) (s : State) :
    (dataPrepared base s).mem.read32 (s.sp + 128#64) = s.mem.read32 (s.readReg64 .x12) := by
  rw [(preparedData base s).memory]
  exact reloadDigest _ _ _

theorem rawDescriptorMemory (s : State) :
    (rawCopyReady s).mem = (s.mem.write64 (s.sp + 112#64) (s.readReg64 .x27 + s.readReg64 .x25)).write64
      (s.sp + 120#64) (s.readReg64 .x14) := by
  simp [rawCopyReady, savePair, State.setMem, State.advancePC, State.writeReg64, State.readReg64,
    RegFile.read, RegFile.write, BitVec.add_assoc]

theorem rawDescriptorValues (s : State) :
    (rawCopyReady s).mem.read64 (s.sp + 112#64) = s.readReg64 .x27 + s.readReg64 .x25 ∧
      (rawCopyReady s).mem.read64 (s.sp + 120#64) = s.readReg64 .x14 ∧
      (rawCopyReady s).readReg64 .x9 = s.readReg64 .x27 + s.readReg64 .x25 ∧
      (rawCopyReady s).readReg64 .x12 = s.readReg64 .x12 ∧ (rawCopyReady s).readReg64 .x14 = s.readReg64 .x14 := by
  let mem := s.mem.write64 (s.sp + 112#64) (s.readReg64 .x27 + s.readReg64 .x25)
  have same : (mem.write64 (s.sp + 120#64) (s.readReg64 .x14)).read64 (s.sp + 112#64) =
      mem.read64 (s.sp + 112#64) :=
    write64_read64_slot mem s.sp (s.readReg64 .x14) 112 120 (by decide) (by decide) (by decide) (by decide)
  have low : (rawCopyReady s).mem.read64 (s.sp + 112#64) = s.readReg64 .x27 + s.readReg64 .x25 := by
    rw [rawDescriptorMemory, same]
    exact write64_read64_same _ _ _
  have high : (rawCopyReady s).mem.read64 (s.sp + 120#64) = s.readReg64 .x14 := by
    rw [rawDescriptorMemory]
    exact write64_read64_same _ _ _
  exact ⟨low, high, rfl, rfl, rfl⟩

end Snappy.FrameUncompress.ARM64
