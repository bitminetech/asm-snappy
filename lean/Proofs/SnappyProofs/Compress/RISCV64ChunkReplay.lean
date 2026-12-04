import SnappyProofs.Compress.RISCV64ChunkInput
import SnappyProofs.Compress.RISCV64CalleeRetain
import SnappyProofs.Compress.RISCV64ChunkBudget

noncomputable section

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

namespace Snappy.Compress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)

theorem SuccessRegisters.retained {p : Placement} {a b : CPU} (initial : SuccessRegisters p a)
    (keeps : ∀ r, Encoder.Preserved r → b.reg r = a.reg r) : SuccessRegisters p b :=
  ⟨(keeps 2 (by simp [Encoder.Preserved])).trans initial.stack, (keeps 9 (by simp [Encoder.Preserved])).trans initial.payload,
    (keeps 18 (by simp [Encoder.Preserved])).trans initial.count, (keeps 19 (by simp [Encoder.Preserved])).trans initial.scratch,
    (keeps 20 (by simp [Encoder.Preserved])).trans initial.output⟩

def chunkPrologue (p : Placement) (processed : Nat) : List Event :=
  Snappy.ReadLength.RISCV64.site p.code 128 4 ::
    (chooseChunkTrace p processed ++ chunkPackTrace p ++ encoderSetupTrace p)

def chunkEpilogue (p : Placement) : List Event := [Snappy.ReadLength.RISCV64.site p.code 166 2]

structure ChunkStep (start : Invocation) (raw : Encoder.Image) (before caller after : Cursor start)
    (processed written : Nat) (bytes : ByteArray) (trace : List Event) : Prop where
  preCall : Path raw start.place (chunkPrologue start.place processed) before.machine caller.machine
  packed : caller.memory = packMemory start.place processed before.memory
  callSetup : EncoderArgs start.place caller.cpu
  callStack : caller.cpu.reg 2 = start.place.stackBase
  callEntry : Encoder.Entry raw (encoderCall start caller processed written)
  callShape : Transfer start (encoderCall start caller processed written)
  callResult : ∃ returned : Cursor start,
    EncoderReturned start raw (encoderCall start caller processed written) returned bytes trace ∧
    Encoder.Path wrapperImage start.place.code (chunkEpilogue start.place) returned.machine after.machine ∧
    returned.memory = after.memory
  path : Path raw start.place (chunkPrologue start.place processed ++ trace ++ chunkEpilogue start.place)
    before.machine after.machine
  pc : after.cpu.pc = start.place.code + 128#64
  position : after.cpu.reg 21 = BitVec.ofNat 64 (processed + chunkSize start.place processed)
  registers : SuccessRegisters start.place after.cpu
  untouched : Untouched before.cpu after.cpu
  restored : FrameSaved start after.memory
  cursor : after.memory.read64 (start.place.stackAt 80) =
    start.place.outputPayload.base + BitVec.ofNat 64 (written + bytes.size)
  bound : bytes.size ≤ chunkSize start.place processed + chunkSize start.place processed / 15 + 1
  traceBound : trace.length ≤ Encoder.retirementBound (chunkSize start.place processed)

theorem chunkStep {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (layout : RawLayout raw) (verified : Encoder.Verified raw) (cur : Cursor start)
    (pc128 : cur.cpu.pc = start.place.code + 128#64) (regs : SuccessRegisters start.place cur.cpu)
    (processed written : Nat) (position : cur.cpu.reg 21 = BitVec.ofNat 64 processed)
    (regular : processed < start.place.bytes.length)
    (budget : written ≤ intermediateBudget processed) (allowed : ProducesOutput start.place)
    (saved : FrameSaved start cur.memory)
    (cursor : cur.memory.read64 (start.place.stackAt 80) = start.place.outputPayload.base + BitVec.ofNat 64 written) :
    ∃ caller after : Cursor start, ∃ bytes trace,
      ChunkStep start raw cur caller after processed written bytes trace := by
  obtain ⟨selected, selectRun, selectPC, selectReg, selectMem⟩ :=
    chunkSelect entry cur pc128 regs processed position (by omega)
  have pc132 : selected.cpu.pc = start.place.code + 132#64 := by
    change selected.cpu.pc = start.place.code + (if processed = start.place.bytes.length then 168#64 else 132#64) at selectPC
    simpa only [ite_eq_right (show processed ≠ start.place.bytes.length by omega)] using selectPC
  have selectRegs : SuccessRegisters start.place selected.cpu := regs.retained (fun r _ => selectReg r)
  obtain ⟨clamped, clampRun, clampPC, clampSize, clampReg, clampMem⟩ :=
    chooseChunk entry selected pc132 selectRegs processed ((selectReg 21).trans position) (by omega)
  have clampRegs : SuccessRegisters start.place clamped.cpu := by
    exact ⟨(clampReg 2 (by decide) (by decide)).trans selectRegs.stack,
      (clampReg 9 (by decide) (by decide)).trans selectRegs.payload,
      (clampReg 18 (by decide) (by decide)).trans selectRegs.count,
      (clampReg 19 (by decide) (by decide)).trans selectRegs.scratch,
      (clampReg 20 (by decide) (by decide)).trans selectRegs.output⟩
  obtain ⟨packed, packRun, packPC, packPosition, packReg, packRAM⟩ :=
    chunkPack entry clamped clampPC clampRegs processed
      ((clampReg 21 (by decide) (by decide)).trans ((selectReg 21).trans position)) clampSize
  have packRegs : SuccessRegisters start.place packed.cpu := by
    exact ⟨(packReg 2 (by decide) (by decide)).trans clampRegs.stack,
      (packReg 9 (by decide) (by decide)).trans clampRegs.payload,
      (packReg 18 (by decide) (by decide)).trans clampRegs.count,
      (packReg 19 (by decide) (by decide)).trans clampRegs.scratch,
      (packReg 20 (by decide) (by decide)).trans clampRegs.output⟩
  obtain ⟨caller, linkRun, linkArgs, linkReg, linkMem⟩ := linkedEncoderArgs entry packed packPC packRegs
  have callerRegs : SuccessRegisters start.place caller.cpu := by
    exact ⟨(linkReg 2 (by decide) (by decide) (by decide) (by decide)).trans packRegs.stack,
      (linkReg 9 (by decide) (by decide) (by decide) (by decide)).trans packRegs.payload,
      (linkReg 18 (by decide) (by decide) (by decide) (by decide)).trans packRegs.count,
      (linkReg 19 (by decide) (by decide) (by decide) (by decide)).trans packRegs.scratch,
      (linkReg 20 (by decide) (by decide) (by decide) (by decide)).trans packRegs.output⟩
  have calleeRAM : caller.memory = packMemory start.place processed cur.memory := by
    rw [linkMem, packRAM, clampMem, selectMem]
  have words := packedWords start.place processed cur.memory
  have callSpan : caller.memory.read64 (start.place.stackAt 88) = chunkPointer start.place processed ∧
      caller.memory.read64 (start.place.stackAt 96) = BitVec.ofNat 64 (chunkSize start.place processed) := by
    rw [calleeRAM]
    exact words.2
  have callCursor : caller.memory.read64 (start.place.stackAt 80) =
      start.place.outputPayload.base + BitVec.ofNat 64 written := by
    rw [calleeRAM, words.1, cursor]
  have capacity := allowed.2.2
  have shape := transfer entry caller processed written regular (chunkRoom budget (by omega) capacity) allowed
    callerRegs.stack
  have ready := encoderPlacement entry layout caller processed written shape linkArgs callerRegs regular capacity
    callSpan callCursor (fun _ _ selected => chunkInput entry caller regular selected)
  obtain ⟨middle, encoded, trace, innerPath, returned, count⟩ :=
    invokeEncoder verified caller processed written shape linkArgs ready
  obtain ⟨after, back, atHead, afterReg, afterMem⟩ := continueChunks entry middle returned.pc
  have localWrites : FrameSaved start caller.memory := by
    rw [calleeRAM]
    exact (saved.writeLocal (slot := 11) (by decide) (by decide) (chunkPointer start.place processed)).writeLocal
      (slot := 12) (by decide) (by decide) (BitVec.ofNat 64 (chunkSize start.place processed))
  have prefixRun : Path raw start.place (chunkPrologue start.place processed) cur.machine caller.machine := by
    exact .next (.wrapper selectRun) (((Path.wrapper clampRun).append (Path.wrapper packRun)).append (Path.wrapper linkRun))
  have lastRun : Encoder.Path wrapperImage start.place.code (chunkEpilogue start.place) middle.machine after.machine :=
    .next back (.done _)
  refine ⟨caller, after, encoded, trace, ⟨prefixRun, calleeRAM, linkArgs, callerRegs.stack, ready, shape, ⟨middle, returned, lastRun, afterMem.symm⟩,
    (prefixRun.append innerPath).append (.wrapper lastRun), atHead, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (afterReg 21).trans ((returned.registers 21 (by simp [Encoder.Preserved])).trans
      ((linkReg 21 (by decide) (by decide) (by decide) (by decide)).trans packPosition))
  · exact (callerRegs.retained returned.registers).retained (fun r _ => afterReg r)
  · intro r stable
    exact (afterReg r).trans ((returned.registers r (stablePreserved stable)).trans
      ((linkReg r (stableApart stable (by decide : (1#5 : Reg) ∈ changedRegisters)) (stableApart stable (by decide : (10#5 : Reg) ∈ changedRegisters)) (stableApart stable (by decide : (11#5 : Reg) ∈ changedRegisters)) (stableApart stable (by decide : (12#5 : Reg) ∈ changedRegisters))).trans
        ((packReg r (stableApart stable (by decide : (7#5 : Reg) ∈ changedRegisters)) (stableApart stable (by decide : (21#5 : Reg) ∈ changedRegisters))).trans
          ((clampReg r (stableApart stable (by decide : (5#5 : Reg) ∈ changedRegisters)) (stableApart stable (by decide : (6#5 : Reg) ∈ changedRegisters))).trans (selectReg r)))))
  · rw [afterMem]
    exact encoderRetainsFrame entry caller processed written shape callerRegs capacity localWrites middle encoded trace returned
  · rw [afterMem]
    have store := returned.cursor
    change middle.memory.read64 (start.place.stackAt 80) =
      start.place.outputPayload.base + BitVec.ofNat 64 written + BitVec.ofNat 64 encoded.size at store
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact store
  · have bound := returned.bound
    change encoded.size ≤ ((start.place.bytes.drop processed).take (chunkSize start.place processed)).length +
      ((start.place.bytes.drop processed).take (chunkSize start.place processed)).length / 15 + 1 at bound
    rwa [chunkLength] at bound
  · change trace.length ≤ Encoder.retirementBound
      (((start.place.bytes.drop processed).take (chunkSize start.place processed)).length) at count
    rwa [chunkLength] at count

end Snappy.Compress.RISCV64
