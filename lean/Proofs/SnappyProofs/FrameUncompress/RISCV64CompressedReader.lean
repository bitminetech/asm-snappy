import SnappyProofs.FrameUncompress.RISCV64RawPhase
import SnappyProofs.FrameUncompress.RISCV64ReaderGuard
import SnappyProofs.FrameUncompress.EthLibFrame
import EthLib.Networking.Proofs.Snappy.Block

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event expectedTrace PreservedRegister)
open EthLib.Networking.Snappy EthLib.Networking.Proofs.Snappy.Block
open Snappy.UncompressBlock.RISCV64 (ByteView)

def compressedBytes (p : Placement) (used frameSize : Nat) : List UInt8 :=
  (readerPlacement p (used + 8) (frameSize - 4)).bytes

def compressedLength (p : Placement) (used frameSize : Nat) : Option (Nat × Nat) :=
  SnappyReference.readLength (compressedBytes p used frameSize)

def compressedReaderTrace (p : Placement) (used frameSize : Nat) : List Event :=
  let n := compressedLength p used frameSize
  readerSetupTrace p ++
    expectedTrace (readerBase p.code) (stackSlot p 10) (p.data + BitVec.ofNat 64 (used + 8))
      (stackSlot p 12) (compressedBytes p used frameSize) ++
      readerGuardTrace p (!n.isSome) (decide (65536 < (n.map Prod.fst).getD 0))

theorem compressedBytesLength {p : Placement} {used size : Nat}
    (available : used + 4 + size ≤ p.bytes.size) (checksum : 4 ≤ size) :
    (compressedBytes p used size).length = size - 4 := by
  unfold compressedBytes readerPlacement
  dsimp only
  rw [List.length_take, List.length_drop, Array.length_toList, Nat.min_eq_left]
  change size - 4 ≤ p.bytes.size - (used + 8)
  omega

theorem lengthReference {input : List UInt8} {declared taken : Nat}
    (read : SnappyReference.readLength input = some (declared, taken)) :
    readPreamble input = .ok (declared, input.drop taken) ∧ declared < 2^64 ∧ taken ≤ input.length := by
  unfold SnappyReference.readLength at read
  cases parsed : readPreamble input with
  | error reason => simp [parsed, Except.toOption] at read
  | ok result =>
    obtain ⟨n, rest⟩ := result
    simp only [parsed, Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at read
    obtain ⟨rfl, rfl⟩ := read
    have size := readPreamble_le parsed
    refine ⟨?_, ?_, by omega⟩
    · rw [← Snappy.FrameUncompress.remainingPreamble parsed]
    · change n ≤ 4294967295 at size
      omega

structure AtBlockSource (start : Invocation) (cursor : Cursor start) (used packedLen n consumed : Nat) (out : ByteArray) : Prop where
  pc : cursor.cpu.pc = start.place.code + 288#64
  loop : HeaderLoop start {cursor.cpu with pc := start.place.code + 62#64} used out.size
  frame : FrameSaved start cursor.memory
  kept : KeptOutsideFrame start cursor.cpu
  capacity : cursor.memory.read64 start.place.output = start.memory.read64 start.place.output
  prior : ByteView cursor.memory (start.place.output + 24#64) out
  input : cursor.memory.read64 (stackSlot start.place 10) = start.place.data + BitVec.ofNat 64 (used + 8)
  count : cursor.memory.read64 (stackSlot start.place 11) = BitVec.ofNat 64 packedLen
  checksum : cursor.memory.read64 (stackSlot start.place 14) = suppliedChecksum start.place (used + 4)
  declared : cursor.cpu.reg 7 = BitVec.ofNat 64 n
  parsed : cursor.cpu.reg 28 = BitVec.ofNat 64 consumed
  encoded : (cursor.cpu.reg 24).toNat = packedLen + 4
  outputSize : out.size + n ≤ start.place.length
  limit : n ≤ 65536
  preamble : consumed ≤ packedLen

def ReaderPhase (start : Invocation) (cursor : Cursor start) (used size : Nat) (out : ByteArray) : Prop :=
  match compressedLength start.place used size with
  | none => Rejected start cursor .corrupt
  | some (n, taken) =>
    if 65536 < n then Rejected start cursor .chunkLength
    else if phaseQuota start.place out < n then Rejected start cursor .tooLong
    else AtBlockSource start cursor used (size - 4) n taken out

private theorem readerPreserves (r : Reg) (kept : Snappy.UncompressBlock.RISCV64.PreservedRegister r) :
    PreservedRegister r := by
  unfold PreservedRegister
  exact (by decide +kernel : ∀ r, Snappy.UncompressBlock.RISCV64.PreservedRegister r →
    r ≠ 5#5 ∧ r ≠ 6#5 ∧ r ≠ 10#5 ∧ r ≠ 12#5 ∧ r ≠ 13#5 ∧
    r ≠ 14#5 ∧ r ≠ 15#5 ∧ r ≠ 16#5 ∧ r ≠ 17#5) r kept

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem compressedReader {start : Invocation} (entry : Entry start)
    {origin before : Cursor start} {used size : Nat} {out : ByteArray}
    (ready : DataPrelude start origin before used size out 256)
    (checked : SnappyProofs.Equal Snappy.ReadLength.RISCV64.contract) :
    ∃ after : Cursor start, Path start.place.code (compressedReaderTrace start.place used size)
      before.machine after.machine ∧ ReaderPhase start after used size out := by
  let bodyLen := size - 4
  let digest := suppliedChecksum start.place (used + 4)
  let parse := compressedLength start.place used size
  have minSize := ready.checksumSize
  have fits := ready.available
  have room : used + 8 + bodyLen ≤ start.place.bytes.size := by dsimp [bodyLen]; omega
  have bounded : bodyLen < 2^64 := by have := entry.dataEnd; omega
  have countBefore : (before.cpu.reg 30).toNat = bodyLen := by
    rw [ready.total, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded]
  obtain ⟨called, setup, prepared⟩ := readerSetupReplay entry before ready.atBody ready.sp
  have valid := readerReady prepared ready.sp ready.atSource countBefore room
  obtain ⟨returned, calledRun⟩ := readerReplay entry called valid
    (readerPlatformFetch entry called (used + 8) bodyLen) checked
  have value : readerValue called (used + 8) bodyLen = parse := rfl
  have register (r : Reg) (abi : Snappy.UncompressBlock.RISCV64.PreservedRegister r)
      (different : r ≠ 1) : returned.cpu.reg r = before.cpu.reg r := by
    have lacks : r ≠ 10 ∧ r ≠ 11 := (by decide +kernel : ∀ r, Snappy.UncompressBlock.RISCV64.PreservedRegister r →
      r ≠ 10 ∧ r ≠ 11) r abi
    exact (calledRun.registers r (readerPreserves r abi)).trans (prepared.registers r different lacks.1 lacks.2)
  have sp := (register 2 (by decide) (by decide)).trans ready.sp
  obtain ⟨after, guard, outcome⟩ := readerGuard entry returned calledRun.returned sp
  have output := ready.layout.regs.outputBound
  have old := ready.layout.enough
  have enough : 24 + out.size ≤ start.place.outputBytes.size := by change _ ≤ max 8 start.place.capacity; omega
  have oldOut : start.place.outputBytes.contains (start.place.output + 24#64) out.size :=
    outputContained entry (offset := 24) (length := out.size) enough
  have original := ready.layout.payload
  have payloadStill :
      ByteView before.memory (start.place.output + 24#64) out := by
    rw [ready.memory]
    exact stackStoreSlice entry origin.memory 14 digest _ _ oldOut original
  have capacityBefore : before.memory.read64 start.place.output = start.memory.read64 start.place.output := by
    rw [ready.memory, stackStoreCapacity entry _ 14, ready.layout.capacity]
  have initialFrame : FrameSaved start before.memory := by
    rw [ready.memory]
    exact ready.layout.frame.writeLocal (slot := 14) (by decide) (by decide) digest
  have callSaved : FrameSaved start called.memory := by
    rw [prepared.memory, readerSetupMemory]
    exact (initialFrame.writeLocal (slot := 10) (by decide) (by decide) _).writeLocal (slot := 11) (by decide) (by decide) _
  have afterFrame : FrameSaved start after.memory := outcome.memory.symm ▸ calledRun.frame callSaved
  have afterKeeps : KeptOutsideFrame start after.cpu := by
    apply ready.kept.update
    intro r abi _ notSaved
    have h : r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 28 :=
      (by decide +kernel : ∀ r, Snappy.UncompressBlock.RISCV64.PreservedRegister r → r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 28) r abi
    exact (outcome.registers r h.1 h.2.1 h.2.2).trans (register r abi
      (fun e => notSaved (e.symm ▸ (by decide : (1 : Reg) ∈ preservedWords))))
  have afterSP := (outcome.registers 2 (by decide) (by decide) (by decide)).trans sp
  have afterReg (r : Reg) (abi : Snappy.UncompressBlock.RISCV64.PreservedRegister r) (other : r ≠ 1) :
      after.cpu.reg r = before.cpu.reg r := by
    have h : r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 28 :=
      (by decide +kernel : ∀ r, Snappy.UncompressBlock.RISCV64.PreservedRegister r → r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 28) r abi
    exact (outcome.registers r h.1 h.2.1 h.2.2).trans (register r abi other)
  have quota : (returned.cpu.reg 19 - returned.cpu.reg 23).toNat = phaseQuota start.place out := by
    have wanted : (returned.cpu.reg 19).toNat = start.place.length := by
      rw [register 19 (by decide) (by decide), ready.regs.length, ready.layout.regs.wanted]
    have produced : (returned.cpu.reg 23).toNat = out.size := by
      rw [register 23 (by decide) (by decide), ready.regs.produced, ready.layout.regs.producedValue]
    have enoughQuota : returned.cpu.reg 23 ≤ returned.cpu.reg 19 := by
      change (returned.cpu.reg 23).toNat ≤ (returned.cpu.reg 19).toNat
      rwa [wanted, produced]
    rw [BitVec.toNat_sub_of_le enoughQuota, wanted, produced, phaseQuota]
  have readerMem := calledRun.memory
  change returned.memory = readerAfterMemory called (used + 8) bodyLen at readerMem
  have initialWords : called.memory =
      (before.memory.write64 (stackSlot start.place 10) (start.place.data + BitVec.ofNat 64 (used + 8))).write64
        (stackSlot start.place 11) (BitVec.ofNat 64 bodyLen) := by rw [prepared.memory, readerSetupMemory, ready.atSource, ready.total]
  have cSlot : called.memory.read64 (stackSlot start.place 14) = digest := by
    rw [initialWords, slotPairWord, ite_eq_right (by decide : (14 : Fin 16) ≠ 11), slotPairWord,
      ite_eq_right (by decide : (14 : Fin 16) ≠ 10), ready.memory, SnappyProofs.ARM64Memory.write64_read64_same]
  have cCapacity : called.memory.read64 start.place.output = start.memory.read64 start.place.output := by
    rw [initialWords, stackStoreCapacity entry _ 11, stackStoreCapacity entry _ 10, capacityBefore]
  have cPayload : ByteView called.memory (start.place.output + 24#64) out := by
    rw [initialWords]
    exact stackStoreSlice entry _ 11 _ _ _ oldOut (stackStoreSlice entry _ 10 _ _ _ oldOut payloadStill)
  have machineTrace : Snappy.ReadLength.RISCV64.invocationTrace (readerInvocation called (used + 8) bodyLen) =
      expectedTrace (readerBase start.place.code) (stackSlot start.place 10)
        (start.place.data + BitVec.ofNat 64 (used + 8)) (stackSlot start.place 12)
        (compressedBytes start.place used size) := rfl
  have outputState := outcome.pc
  rw [quota] at outputState
  by_cases invalid : parse = none
  · have status : returned.cpu.reg 10 = 2#64 := by rw [calledRun.status, value, invalid]; rfl
    have unchanged : returned.memory = called.memory := by rw [readerMem, readerAfterMemory, value, invalid]
    have afterMem := outcome.memory.trans unchanged
    have pc : after.cpu.pc = start.place.code + 446#64 := by rw [status] at outputState; exact outputState
    refine ⟨after, ?_, ?_⟩
    · have all := (setup.append (machineTrace ▸ calledRun.path)).append guard
      rw [status] at all
      simpa only [compressedReaderTrace, show compressedLength start.place used size = none from invalid,
        Option.isSome_none, Bool.not_false, readerGuardTrace, decide_true, ite_true, List.append_nil,
        show decide (2#64 ≠ 0#64) = true by decide, List.append_assoc] using all
    · unfold ReaderPhase
      rw [show compressedLength start.place used size = none from invalid]
      exact ⟨⟨afterSP, afterFrame, afterKeeps⟩, pc, by decide, afterMem.symm ▸ cCapacity⟩
  · cases parsed : parse with
    | none => exact False.elim (invalid parsed)
    | some pair =>
      obtain ⟨n, taken⟩ := pair
      have proper := lengthReference (show SnappyReference.readLength (compressedBytes start.place used size) = some (n, taken) from parsed)
      have nRange := proper.2.1
      have takeRange := proper.2.2
      rw [compressedBytesLength fits minSize] at takeRange
      have status : returned.cpu.reg 10 = 0#64 := by rw [calledRun.status, value, parsed]; rfl
      have updated : returned.memory = (called.memory.write64 (stackSlot start.place 12) (BitVec.ofNat 64 n)).write64
          (stackSlot start.place 13) (BitVec.ofNat 64 taken) := by
        rw [readerMem, readerAfterMemory, value, parsed]
      have nWord : returned.memory.read64 (stackSlot start.place 12) = BitVec.ofNat 64 n := by
        rw [updated, slotPairWord, ite_eq_right (by decide : (12 : Fin 16) ≠ 13), slotPairWord, ite_eq_left rfl]
      have nNat : (returned.memory.read64 (stackSlot start.place 12)).toNat = n := by
        rw [nWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nRange]
      have usedWord : returned.memory.read64 (stackSlot start.place 13) = BitVec.ofNat 64 taken := by
        rw [updated, slotPairWord, ite_eq_left rfl]
      have packed := outcome.readWords status
      have unchanged := outcome.memory
      have afterCapacity : after.memory.read64 start.place.output = start.memory.read64 start.place.output := by
        rw [unchanged, updated, stackStoreCapacity entry _ 13, stackStoreCapacity entry _ 12, cCapacity]
      rw [status, nNat] at outputState
      refine ⟨after, ?_, ?_⟩
      · have all := (setup.append (machineTrace ▸ calledRun.path)).append guard
        rw [status, nNat] at all
        simpa only [compressedReaderTrace, show compressedLength start.place used size = some (n, taken) from parsed,
          Option.isSome_some, Bool.not_true, Option.map_some, Option.getD_some, show decide (0#64 ≠ 0#64) = false by decide, List.append_assoc] using all
      · unfold ReaderPhase
        rw [show compressedLength start.place used size = some (n, taken) from parsed]
        change (if 65536 < n then Rejected start after .chunkLength else if phaseQuota start.place out < n then Rejected start after .tooLong else AtBlockSource start after used (size - 4) n taken out)
        by_cases big : 65536 < n
        · rw [ite_eq_left big]
          have fail : after.cpu.pc = start.place.code + 462#64 := by simp only [show ¬(0#64 ≠ 0#64) by decide, ite_false, ite_eq_left big] at outputState; exact outputState
          exact ⟨⟨afterSP, afterFrame, afterKeeps⟩, fail, by decide, afterCapacity⟩
        · rw [ite_eq_right big]
          by_cases lacks : phaseQuota start.place out < n
          · rw [ite_eq_left lacks]
            have fail : after.cpu.pc = start.place.code + 474#64 := by
              simp only [show ¬(0#64 ≠ 0#64) by decide, ite_false, ite_eq_right big, ite_eq_left lacks] at outputState
              exact outputState
            exact ⟨⟨afterSP, afterFrame, afterKeeps⟩, fail, by decide, afterCapacity⟩
          · rw [ite_eq_right lacks]
            have passed : after.cpu.pc = start.place.code + 288#64 := by
              simp only [show ¬(0#64 ≠ 0#64) by decide, ite_false, ite_eq_right big, ite_eq_right lacks] at outputState
              exact outputState
            have stable : LoopRegs before.cpu after.cpu :=
              ⟨afterReg 2 (by decide) (by decide), afterReg 9 (by decide) (by decide), afterReg 18 (by decide) (by decide),
                afterReg 19 (by decide) (by decide), afterReg 20 (by decide) (by decide), afterReg 21 (by decide) (by decide),
                afterReg 22 (by decide) (by decide), afterReg 23 (by decide) (by decide)⟩
            have g : LoopRegs origin.cpu { after.cpu with pc := start.place.code + 62#64 } := ready.regs.trans (stable.atPC _)
            have restore := ready.layout.regs.transport g rfl
            refine ⟨passed, restore, afterFrame, afterKeeps, afterCapacity, ?_, ?_, ?_, ?_,
              packed.1.trans nWord, packed.2.trans usedWord, ?_, ?_, by omega, takeRange⟩
            · rw [unchanged, updated]
              exact stackStoreSlice entry _ 13 _ _ _ oldOut (stackStoreSlice entry _ 12 _ _ _ oldOut cPayload)
            · rw [unchanged, updated, slotPairWord, ite_eq_right (by decide : (10 : Fin 16) ≠ 13), slotPairWord,
                ite_eq_right (by decide : (10 : Fin 16) ≠ 12), initialWords,
                slotPairWord, ite_eq_right (by decide : (10 : Fin 16) ≠ 11), slotPairWord, ite_eq_left rfl]
            · rw [unchanged, updated, slotPairWord, ite_eq_right (by decide : (11 : Fin 16) ≠ 13), slotPairWord,
                ite_eq_right (by decide : (11 : Fin 16) ≠ 12), initialWords, slotPairWord, ite_eq_left rfl]
            · rw [unchanged, updated, slotPairWord, ite_eq_right (by decide : (14 : Fin 16) ≠ 13), slotPairWord,
                ite_eq_right (by decide : (14 : Fin 16) ≠ 12), cSlot]
            · change (after.cpu.reg 24).toNat = bodyLen + 4
              rw [afterReg 24 (by decide) (by decide), ready.bodyLength]
              dsimp [bodyLen]
              omega
            · unfold phaseQuota at lacks
              omega

end Snappy.FrameUncompress.RISCV64
