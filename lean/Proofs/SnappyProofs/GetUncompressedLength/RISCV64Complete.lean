import SnappyProofs.GetUncompressedLength.RISCV64Restore

noncomputable section

namespace Snappy.GetUncompressedLength.RISCV64

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar SnappyProofs.ARM64Memory
open Snappy.ReadLength.RISCV64 (Event separatedPoint PreservedRegister)

theorem publishedFrameSaved {start : Invocation} (entry : Entry start) :
    FrameSaved start (publishedMemory start) := by
  unfold publishedMemory
  split
  · exact resultFrameSaved start
  · rename_i n used _
    intro index bound
    rw [write64_read64_outside]
    · exact resultFrameSaved start index bound
    · intro i iBound j jBound equal
      have inside : start.place.stack.contains (start.place.stackAt (8 * index)) 8 :=
        stackWithin entry (by omega) (by decide)
      have a := (containedAt (entry.valid start.place.stack (by simp)) inside iBound).2
      have output := (containedAt (entry.valid start.place.output (by simp))
        (outputWordInside entry (outputWordOwned start.place)) jBound).2
      exact separatedPoint (entry.stackSeparate start.place.output (by simp)) a (equal.symm ▸ output)

private theorem callerInactive {r : Reg} (preserved : PreservedReg r) (sp : r ≠ 2#5) (saved : r ∉ preservedWords) :
    r ≠ 1#5 ∧ r ≠ 5#5 ∧ r ≠ 9#5 ∧ r ≠ 10#5 ∧ r ≠ 11#5 ∧ PreservedRegister r := by
  have cases : ∀ r : Reg, PreservedReg r → r ≠ 2#5 → r ∉ preservedWords →
      r ≠ 1#5 ∧ r ≠ 5#5 ∧ r ≠ 9#5 ∧ r ≠ 10#5 ∧ r ≠ 11#5 ∧ PreservedRegister r := by
    unfold PreservedReg PreservedRegister preservedWords
    decide +kernel
  exact cases r preserved sp saved

private theorem regWithPC (cpu : CPU) (pc : Addr) (r : Reg) :
    ({cpu with pc := pc} : CPU).reg r = cpu.reg r := rfl

private theorem beforeReaderKeeps (start : Invocation) {r : Reg}
    (link : r ≠ 1#5) (sp : r ≠ 2#5) (tmp : r ≠ 5#5) (saved : r ≠ 9#5) (arg : r ≠ 10#5) (out : r ≠ 11#5) :
    (beforeReaderCPU start).reg r = start.view.reg r := by
  rw [beforeReaderCPU, regWithPC]
  by_cases zero : r = 0#5
  · subst r
    exact (reg_zero _).trans (reg_zero start.view).symm
  · simp only [resultCPU, spanCPU, countCPU, payloadCPU, loadOffsetCPU, saveOutputCPU, frameCPU, registerAdvance,
      reg_put, show r ≠ (0 : Reg) from zero, show r ≠ (1 : Reg) from link,
      show r ≠ (2 : Reg) from sp, show r ≠ (5 : Reg) from tmp,
      show r ≠ (9 : Reg) from saved, show r ≠ (10 : Reg) from arg, show r ≠ (11 : Reg) from out, ite_false]

def fullTrace (start : Invocation) (reader : List Event) : List Event :=
  beforeReaderTrace start.place ++ reader ++
    publishTrace start.place (SnappyReference.readLength start.place.bytes).isSome ++ returnTrace start.place

def finalInvocation (start : Invocation) (final : Cursor start) : Invocation :=
  { start with machine := final.machine }

structure Completed (start : Invocation) (ready afterReader final : Cursor start)
    (readerSteps : Nat) (readerTrace : List Event) : Prop where
  setupCPU : ready.cpu = beforeReaderCPU start
  setupMemory : ready.memory = beforeReaderMemory start
  reader : ReaderReturned start ready afterReader readerSteps readerTrace
  executed : Runs start (finalInvocation start final) (fullTrace start readerTrace).length (fullTrace start readerTrace)
  bounded : (fullTrace start readerTrace).length ≤ 117
  status : final.cpu.reg 10#5 = readerStatus start
  memory : final.memory = publishedMemory start
  abi : ABI start (finalInvocation start final)

theorem complete (reader : SnappyProofs.Equal Snappy.ReadLength.RISCV64.contract) {start : Invocation}
    (entry : Entry start) :
    ∃ ready afterReader final readerSteps readerTrace, Completed start ready afterReader final readerSteps readerTrace := by
  obtain ⟨ready, prefixPath, setupCPU, setupMem⟩ := setupReplay entry
  obtain ⟨decoded, readerSteps, trace, returned⟩ := runReader reader entry ready setupCPU setupMem
  obtain ⟨published, wrote, epilogue, kept, pubMemory⟩ := publish entry returned
  have pubStack : published.cpu.reg 2#5 = start.place.stack.base := (kept 2#5 (by decide)).trans returned.sp
  have frame : FrameSaved start published.memory := pubMemory.symm ▸ publishedFrameSaved entry
  obtain ⟨restored, restoredPath, atRelease, restoredRegs, restoreMem⟩ := restoreFrame entry published epilogue pubStack frame
  have restoreSP := restoredRegs 2#5
  have restoreRA := restoredRegs 1#5
  rw [ite_eq_right (by decide +kernel : (2#5 : Reg) ∉ preservedWords)] at restoreSP
  rw [ite_eq_left (by decide +kernel : (1#5 : Reg) ∈ preservedWords)] at restoreRA
  obtain ⟨final, endPath, pc, finalRegs, endMem⟩ := returnToCaller entry restored atRelease (restoreSP.trans pubStack) restoreRA
  have publishedStatus := (kept 10#5 (by decide)).trans returned.status
  have restoreStatus := restoredRegs 10#5
  rw [ite_eq_right (by decide +kernel : (10#5 : Reg) ∉ preservedWords)] at restoreStatus
  have status := finalRegs 10#5
  rw [ite_eq_right (by decide : (10#5 : Reg) ≠ 2#5)] at status
  have returnedPC : final.machine.regs.get? .PC = some (start.view.reg 1#5) :=
    final.registers.pc.trans (congrArg some pc)
  have inner := linkReader (base := start.place.code) returned.actual.2.2.2
  have run : Runs start (finalInvocation start final) (fullTrace start trace).length (fullTrace start trace) := by
    refine ⟨rfl, rfl, returnedPC, ?_⟩
    exact ((prefixPath.append inner).append wrote).append (restoredPath.append endPath)
  refine ⟨ready, decoded, final, readerSteps, trace, setupCPU, setupMem, returned, run, ?_,
    status.trans (restoreStatus.trans publishedStatus), endMem.trans (restoreMem.trans pubMemory), returnedPC, ?_⟩
  · have before : (beforeReaderTrace start.place).length = 19 := by rfl
    have after : (returnTrace start.place).length = 11 := by rfl
    have len := returned.actual.2.1
    have checked := returned.bound
    unfold fullTrace
    simp only [List.length_append, before, after, len]
    have pubSize : ∀ success : Bool, (publishTrace start.place success).length ≤ 3 := by
      intro success
      cases success
      · change 1 ≤ 3; decide
      · change 3 ≤ 3; decide
    have pub := pubSize (SnappyReference.readLength start.place.bytes).isSome
    omega
  · intro r preserved
    have result := finalRegs r
    by_cases sp : r = 2#5
    · subst r
      rw [ite_eq_left rfl] at result
      exact (final.registers.gprs 2#5).trans (congrArg some result)
    · rw [ite_eq_right sp] at result
      have stack := restoredRegs r
      by_cases saved : r ∈ preservedWords
      · rw [ite_eq_left saved] at stack
        exact (final.registers.gprs r).trans (congrArg some (result.trans stack))
      · rw [ite_eq_right saved] at stack
        obtain ⟨link, tmp, s1, arg, output, callee⟩ := callerInactive preserved sp saved
        have prefixPreserved : ready.cpu.reg r = start.view.reg r := by
          rw [setupCPU]
          exact beforeReaderKeeps start link sp tmp s1 arg output
        have unchanged := result.trans (stack.trans ((kept r tmp).trans ((returned.preserved r callee).trans prefixPreserved)))
        exact (final.registers.gprs r).trans (congrArg some unchanged)

end Snappy.GetUncompressedLength.RISCV64
