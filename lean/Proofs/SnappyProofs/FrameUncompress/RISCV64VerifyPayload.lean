import SnappyProofs.FrameUncompress.RISCV64Scratch
import SnappyProofs.FrameUncompress.RISCV64CrcCompare
import SnappyProofs.FrameUncompress.RISCV64CrcSchedule
import SnappyProofs.FrameUncompress.RISCV64AdvanceChunk
import SnappyProofs.FrameUncompress.RISCV64Finish

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.UncompressBlock.RISCV64 (ByteView PreservedRegister)
open Snappy.Crc32c.RISCV64 (maskedOutput)

structure AtChecksum (start : Invocation) (cursor : Cursor start) (used : Nat)
    (previous chunk : ByteArray) (digest : Addr) : Prop where
  registers : HeaderLoop start {cursor.cpu with pc := start.place.code + 62#64} used previous.size
  pc : cursor.cpu.pc = start.place.code + 322#64
  frame : FrameSaved start cursor.memory
  untouched : KeptOutsideFrame start cursor.cpu
  capacity : cursor.memory.read64 start.place.output = start.memory.read64 start.place.output
  enough : 24 + start.place.length ≤ start.place.capacity
  newSize : previous.size + chunk.size ≤ start.place.length
  prior : ByteView cursor.memory (start.place.output + 24#64) previous
  bytes : ByteView cursor.memory (start.place.output + BitVec.ofNat 64 (24 + previous.size)) chunk
  pointer : cursor.memory.read64 (stackSlot start.place 12) = start.place.output + BitVec.ofNat 64 (24 + previous.size)
  count : cursor.memory.read64 (stackSlot start.place 13) = BitVec.ofNat 64 chunk.size
  expected : cursor.memory.read64 (stackSlot start.place 14) = digest

def verifyPayloadTrace (p : Placement) (previous : Nat) (payload : ByteArray) (digest : Addr) : List Event :=
  crcSetupTrace p ++ crcSchedule p (24 + previous) payload ++ crcCompareTrace p (decide (maskedOutput payload = digest))

set_option maxRecDepth 48000 in
set_option maxHeartbeats 10000000 in
theorem verifyPayload {start : Invocation} (entry : Entry start) (before : Cursor start)
    {used : Nat} {previous chunk : ByteArray} {digest : Addr}
    (ready : AtChecksum start before used previous chunk digest) :
    ∃ after : Cursor start, Path start.place.code (verifyPayloadTrace start.place previous.size chunk digest)
      before.machine after.machine ∧
      (∀ r : Reg, PreservedRegister r → r ≠ 1 → r ≠ 23 → after.cpu.reg r = before.cpu.reg r) ∧
      after.cpu.reg 24 = before.cpu.reg 24 ∧
      if maskedOutput chunk = digest then AtAdvance start after used (previous ++ chunk)
      else Rejected start after .checksum := by
  classical
  have total := ready.newSize
  have enough := ready.enough
  have fits : 24 + previous.size + chunk.size ≤ start.place.outputBytes.size := by
    change _ ≤ max 8 start.place.capacity
    omega
  have lenBound : chunk.size < 2^64 := by have h := entry.outputEnd; omega
  have n : (before.memory.read64 (stackSlot start.place 13)).toNat = chunk.size := by
    rw [ready.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lenBound]
  have sp : before.cpu.reg 2 = start.place.stack := ready.registers.stack
  obtain ⟨called, setup, setupInfo⟩ := crcSetupReplay entry before ready.pc sp
  have valid := crcReady setupInfo sp ready.pointer n fits ready.bytes
  obtain ⟨returned, run⟩ := crcReplay entry called valid (crcCode entry called)
  have returndata : returned.memory = before.memory.write64 (stackSlot start.place 10) (maskedOutput chunk) := by
    rw [run.memory, setupInfo.memory]
  have returnSP := (run.registers 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans valid.sp
  have matchDigest : crcChecked start.place returned.memory ↔ maskedOutput chunk = digest := by
    unfold crcChecked
    rw [run.result, returndata, slotPairWord, ite_eq_right (by decide : (14 : Fin 16) ≠ 10), ready.expected]
  have resultSize : returned.memory.read64 (stackSlot start.place 13) = BitVec.ofNat 64 chunk.size := by
    rw [returndata, slotPairWord, ite_eq_right (by decide : (13 : Fin 16) ≠ 10), ready.count]
  obtain ⟨after, compare, atNext, produced, compareRegs, afterMemory⟩ := crcCompareReplay entry returned run.pc returnSP
  have compareSame : after.memory = before.memory.write64 (stackSlot start.place 10) (maskedOutput chunk) :=
    afterMemory.trans returndata
  have beforeCompare (r : Reg) (h1 : r ≠ 1) (h5 : r ≠ 5) (h6 : r ≠ 6) (h10 : r ≠ 10)
      (h11 : r ≠ 11) (h12 : r ≠ 12) (h13 : r ≠ 13) (h14 : r ≠ 14) (h15 : r ≠ 15) (h16 : r ≠ 16) :
      returned.cpu.reg r = before.cpu.reg r :=
    (run.registers r h5 h6 h10 h12 h13 h14 h15 h16).trans (setupInfo.registers r h1 h10 h11)
  have finalKept (r : Reg) (abi : PreservedRegister r) (h1 : r ≠ 1) (h23 : r ≠ 23) :
      after.cpu.reg r = before.cpu.reg r := by
    have h : r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 :=
      (by decide +kernel : ∀ r, PreservedRegister r →
        r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16) r abi
    obtain ⟨h5, h6, h10, h11, h12, h13, h14, h15, h16⟩ := h
    exact (compareRegs r h5 h6 h23).trans (beforeCompare r h1 h5 h6 h10 h11 h12 h13 h14 h15 h16)
  have saved : FrameSaved start after.memory := by
    rw [afterMemory]
    exact run.frame (setupInfo.memory.symm ▸ ready.frame)
  have keep : KeptOutsideFrame start after.cpu := by
    apply ready.untouched.update
    intro r abi _ notSaved
    exact finalKept r abi (fun h => notSaved (h.symm ▸ (by decide : (1 : Reg) ∈ preservedWords)))
      (fun h => notSaved (h.symm ▸ (by decide : (23 : Reg) ∈ preservedWords)))
  have capacity : after.memory.read64 start.place.output = start.memory.read64 start.place.output := by
    rw [compareSame, stackStoreCapacity entry before.memory 10, ready.capacity]
  have sizeReg := finalKept 24 (by decide) (by decide) (by decide)
  have runPath := crcScheduleExact valid ▸ run.path
  simp only [matchDigest] at atNext produced compare
  refine ⟨after, ?_, finalKept, sizeReg, ?_⟩
  · exact (setup.append runPath).append compare
  · split
    · rename_i equal
      have reached : after.cpu.pc = start.place.code + 422#64 := by rwa [ite_eq_left equal] at atNext
      have declared : after.cpu.reg 23 = before.cpu.reg 23 + BitVec.ofNat 64 chunk.size := by
        rw [ite_eq_left equal, resultSize, beforeCompare 23 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at produced
        exact produced
      have updated : (after.cpu.reg 23).toNat = (previous ++ chunk).size := by
        have geometry := entry.outputEnd
        have prevSize : (before.cpu.reg 23).toNat = previous.size := ready.registers.producedValue
        rw [declared, BitVec.toNat_add, prevSize, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lenBound,
          Nat.mod_eq_of_lt (by omega : previous.size + chunk.size < 2^64), ByteArray.size_append]
      have proof : HeaderLoop start {after.cpu with pc := start.place.code + 62#64} used (previous ++ chunk).size := by
        let original := ready.registers
        refine ⟨rfl, (finalKept 2 (by decide) (by decide) (by decide)).trans original.stack,
          (finalKept 9 (by decide) (by decide) (by decide)).trans original.data, ?_, ?_,
          (finalKept 20 (by decide) (by decide) (by decide)).trans original.output,
          (finalKept 21 (by decide) (by decide) (by decide)).trans original.consumed,
          (finalKept 22 (by decide) (by decide) (by decide)).trans original.usedWord, ?_, updated, original.inputBound, ?_⟩
        · exact (congrArg BitVec.toNat (finalKept 18 (by decide) (by decide) (by decide))).trans original.size
        · exact (congrArg BitVec.toNat (finalKept 19 (by decide) (by decide) (by decide))).trans original.wanted
        · exact (congrArg BitVec.toNat (finalKept 22 (by decide) (by decide) (by decide))).trans original.usedValue
        · rwa [ByteArray.size_append]
      have former : start.place.outputBytes.contains (start.place.output + 24#64) previous.size :=
        outputContained entry (offset := 24) (length := previous.size) (by omega)
      have latter := outputContained entry (offset := 24 + previous.size) (length := chunk.size) fits
      refine ⟨proof, reached, saved, keep, capacity, enough, ?_⟩
      rw [compareSame]
      exact appendPayload (stackStoreSlice entry before.memory 10 _ _ previous former ready.prior)
        (stackStoreSlice entry before.memory 10 _ _ chunk latter ready.bytes)
    · rename_i equal
      have reached : after.cpu.pc = start.place.code + 466#64 := by rwa [ite_eq_right equal] at atNext
      exact ⟨⟨(finalKept 2 (by decide) (by decide) (by decide)).trans sp, saved, keep⟩, reached,
        by decide, capacity⟩

end Snappy.FrameUncompress.RISCV64
