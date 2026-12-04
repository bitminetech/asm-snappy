import SnappyProofs.FrameUncompress.RISCV64CompressedReader
import SnappyProofs.FrameUncompress.RISCV64BlockReady
import SnappyProofs.FrameUncompress.RISCV64BlockRun

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event site separatedPoint)
open Snappy.UncompressBlock.RISCV64 (ByteView PreservedRegister publicSchedule statusValue PrefixCovered)

def packedElements (p : Placement) (used packed taken : Nat) : List UInt8 :=
  (blockPlacement p (used + 8 + taken) (packed - taken) 0 0).input

def packedResult (p : Placement) (used packed n taken : Nat) : Option ByteArray :=
  (SnappyReference.uncompressBlock (packedElements p used packed taken) n).toOption

def compressedPayloadTrace (p : Placement) (used previous packed n taken : Nat) : List Event :=
  blockSourceTrace p ++ blockDestTrace p ++ blockSetupTrace p ++
    publicSchedule (blockPlacement p (used + 8 + taken) (packed - taken) (24 + previous) n) ++ [site p.code 320 2]

structure CompressedBranch (start : Invocation) (after : Cursor start) (used packed n taken : Nat) (old : ByteArray) : Prop where
  encoded : (after.cpu.reg 24).toNat = packed + 4
  steps : (compressedPayloadTrace start.place used old.size packed n taken).length ≤
    (packed - taken) * (7 * (packed - taken) + 7 * n + 44) + 40
  phase :
    match packedResult start.place used packed n taken with
    | none => Rejected start after .corrupt
    | some bytes => bytes.size = n ∧ AtChecksum start after used old bytes (suppliedChecksum start.place (used + 4)) ∧
        PrefixCovered (start.place.output + BitVec.ofNat 64 (24 + old.size))
          (compressedPayloadTrace start.place used old.size packed n taken) bytes.size

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
theorem compressedPayload {start : Invocation} (entry : Entry start) (before : Cursor start)
    {used packed n taken : Nat} {old : ByteArray}
    (ready : AtBlockSource start before used packed n taken old)
    (capacity : 24 + start.place.length ≤ start.place.capacity)
    (inSource : used + 8 + packed ≤ start.place.bytes.size)
    (verified : SnappyProofs.Equal blockExpected) :
    ∃ after : Cursor start, Path start.place.code (compressedPayloadTrace start.place used old.size packed n taken)
      before.machine after.machine ∧ CompressedBranch start after used packed n taken old := by
  have sp : before.cpu.reg 2 = start.place.stack := ready.loop.stack
  have output : before.cpu.reg 20 = start.place.output := ready.loop.output
  have current : before.cpu.reg 23 = BitVec.ofNat 64 old.size := regNat _ _ ready.loop.producedValue
  have outFits : 24 + old.size + n ≤ start.place.outputBytes.size := by
    change _ ≤ max 8 start.place.capacity
    have h := ready.outputSize
    omega
  obtain ⟨source, srcTrace, first⟩ := blockSourceReplay entry before ready.pc sp
  have sSP := (first.registers 2 (by decide)).trans sp
  have sOutput := (first.registers 20 (by decide)).trans output
  obtain ⟨destination, dstTrace, second⟩ := blockDest entry source first.pc sSP sOutput
  have dSP := (second.registers 2 (by decide)).trans sSP
  obtain ⟨called, jump, linked⟩ := blockSetupReplay entry destination second.pc dSP
  have armed := blockPacked first second linked sp ready.input ready.count ready.parsed current ready.declared
    ready.preamble inSource outFits
  let src := used + 8 + taken
  let consumed := packed - taken
  let dst := 24 + old.size
  have checked : BlockReady start called src consumed dst n := armed
  obtain ⟨returned, ran⟩ := blockReplay entry called checked verified
  have backSP := (ran.registers 2 (by decide)).trans checked.sp
  let branch : AtRow 320 2 (.C_BNEZ (63, .Cregidx 2)) := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨after, step, view, same⟩ := statusBranch entry returned 63 branch ran.pc (target := 446)
    (by decide +kernel) (by decide) rfl
  have keep (r : Reg) (abi : PreservedRegister r) (h1 : r ≠ 1) :
      after.cpu.reg r = before.cpu.reg r := by
    have excludes : r ≠ 5 ∧ r ≠ 10 ∧ r ≠ 11 :=
      (by decide +kernel : ∀ r, PreservedRegister r → r ≠ 5 ∧ r ≠ 10 ∧ r ≠ 11) r abi
    have sameReg : after.cpu.reg r = returned.cpu.reg r := by rw [view]; rfl
    exact sameReg.trans ((ran.registers r abi).trans ((linked.registers r h1 excludes.2.1 excludes.2.2).trans
      ((second.registers r excludes.1).trans (first.registers r excludes.1))))
  have afterKept : KeptOutsideFrame start after.cpu := by
    apply ready.kept.update
    intro r abi _ notSaved
    exact keep r abi (fun eq => notSaved (eq.symm ▸ (by decide : (1 : Reg) ∈ preservedWords)))
  have registers : LoopRegs before.cpu after.cpu :=
    ⟨keep 2 (by decide) (by decide), keep 9 (by decide) (by decide),
     keep 18 (by decide) (by decide), keep 19 (by decide) (by decide),
     keep 20 (by decide) (by decide), keep 21 (by decide) (by decide),
     keep 22 (by decide) (by decide), keep 23 (by decide) (by decide)⟩
  have loop : HeaderLoop start {after.cpu with pc := start.place.code + 62#64} used old.size :=
    ready.loop.transport ⟨registers.sp, registers.data, registers.count, registers.length, registers.output, registers.consumed, registers.used, registers.produced⟩ rfl
  have frame : FrameSaved start after.memory := by
    rw [same]
    apply ran.frame
    rw [linked.memory, second.memory, blockDestMemory, first.memory, blockSourceMemory]
    exact ((((ready.frame.writeLocal (slot := 10) (by decide) (by decide) _).writeLocal
      (slot := 11) (by decide) (by decide) _).writeLocal (slot := 12) (by decide) (by decide) _).writeLocal
      (slot := 13) (by decide) (by decide) _)
  have capBefore : called.memory.read64 start.place.output = start.memory.read64 start.place.output := by
    rw [linked.memory, second.memory, blockDestMemory, first.memory, blockSourceMemory]
    rw [stackStoreCapacity entry _ 13, stackStoreCapacity entry _ 12, stackStoreCapacity entry _ 11,
      stackStoreCapacity entry _ 10, ready.capacity]
  have oldRoom : start.place.outputBytes.contains (start.place.output + 24#64) old.size :=
    outputContained entry (offset := 24) (length := old.size) (by omega)
  have prior : ByteView called.memory (start.place.output + 24#64) old := by
    rw [linked.memory, second.memory, blockDestMemory, first.memory, blockSourceMemory]
    exact stackStoreSlice entry _ 13 _ _ _ oldRoom (stackStoreSlice entry _ 12 _ _ _ oldRoom
      (stackStoreSlice entry _ 11 _ _ _ oldRoom (stackStoreSlice entry _ 10 _ _ _ oldRoom ready.prior)))
  have disjoint := prefixSeparateFromWrites entry outFits
  have preserve : KeepsPrefix start.place called.memory after.memory old.size := by
    rw [same]
    exact ⟨fun a whereAt => ran.cells a (fun hit => separatedPoint disjoint.2 whereAt hit),
      fun a whereAt => ran.cells a (fun hit => separatedPoint disjoint.1 whereAt hit)⟩
  have stableCap := (prefixCapacity entry preserve).trans capBefore
  have checksum : after.memory.read64 (stackSlot start.place 14) = suppliedChecksum start.place (used + 4) := by
    rw [same, ran.stackWords 14, linked.memory, second.memory, blockDestMemory, first.memory, blockSourceMemory,
      slotPairWord, ite_eq_right (by decide : (14 : Fin 16) ≠ 13), slotPairWord, ite_eq_right (by decide : (14 : Fin 16) ≠ 12),
      slotPairWord, ite_eq_right (by decide : (14 : Fin 16) ≠ 11), slotPairWord, ite_eq_right (by decide : (14 : Fin 16) ≠ 10),
      ready.checksum]
  have target : after.cpu.pc = start.place.code + BitVec.ofNat 64 (if returned.cpu.reg 10#5 = 0#64 then 322 else 446) :=
    congrArg CPU.pc view
  have elapsed := (((srcTrace.append dstTrace).append jump).append ran.path).append (Path.step step (.done _))
  have result : blockResult called src consumed dst n = packedResult start.place used packed n taken := rfl
  refine ⟨after, elapsed, ⟨?_, ?_, ?_⟩⟩
  · rw [keep 24 (by decide) (by decide), ready.encoded]
  · have bound := ran.steps
    change (publicSchedule (blockPlacement start.place src consumed dst n)).length ≤
      consumed * (7 * consumed + 7 * n + 44) + 11 at bound
    unfold compressedPayloadTrace
    simp only [List.length_append]
    have a : (blockSourceTrace start.place).length ≤ 10 := by change 6 ≤ 10; decide
    have b : (blockDestTrace start.place).length ≤ 10 := by change 4 ≤ 10; decide
    have c : (blockSetupTrace start.place).length ≤ 8 := by change 3 ≤ 8; decide
    change _ + _ + _ + (publicSchedule (blockPlacement start.place src consumed dst n)).length + 1 ≤
      consumed * (7 * consumed + 7 * n + 44) + 40
    omega
  · cases ans : packedResult start.place used packed n taken with
    | none =>
      have fail : returned.cpu.reg 10#5 = 2#64 := by
        change returned.cpu.reg (10 : Reg) = _
        rw [ran.status, result, ans]
        rfl
      have atFail : after.cpu.pc = start.place.code + 446#64 := by rw [fail] at target; exact target
      exact ⟨⟨(keep 2 (by decide) (by decide)).trans sp, frame, afterKept⟩, atFail, by decide, stableCap⟩
    | some bytes =>
      have success : returned.cpu.reg 10#5 = 0#64 := by
        change returned.cpu.reg (10 : Reg) = _
        rw [ran.status, result, ans]
        rfl
      have atCRC : after.cpu.pc = start.place.code + 322#64 := by rw [success] at target; exact target
      have accepted : blockResult called src consumed dst n = some bytes := result.trans ans
      obtain ⟨bytesSize, bytesView⟩ := ran.output bytes accepted
      have outputView : ByteView after.memory (start.place.output + BitVec.ofNat 64 dst) bytes := same.symm ▸ bytesView
      have limit := ready.outputSize
      refine ⟨bytesSize, ⟨loop, atCRC, frame, afterKept, stableCap, capacity, by omega,
        prefixRead entry preserve (by omega) prior, outputView, ?_, ?_, checksum⟩, ?_⟩
      · rw [same, ran.stackWords 12]
        exact checked.outputPtr
      · rw [same, ran.stackWords 13, bytesSize]
        exact checked.outputLength
      · have covered := ran.coverage bytes accepted
        unfold compressedPayloadTrace
        intro i small
        have own := ((covered i small).extend (later := [site start.place.code 320 2])).prepend
          (earlier := blockSourceTrace start.place ++ blockDestTrace start.place ++ blockSetupTrace start.place)
        simpa only [List.append_assoc] using own

end Snappy.FrameUncompress.RISCV64
