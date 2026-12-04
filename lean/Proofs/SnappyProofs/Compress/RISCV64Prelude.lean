import SnappyProofs.Compress.RISCV64ExpectedCore
import SnappyProofs.Compress.RISCV64CalleeEntry
import SnappyProofs.Compress.RISCV64Refusal
import SnappyProofs.Compress.RISCV64Stable

noncomputable section

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

namespace Snappy.Compress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event separatedPoint)

def prologueTrace (p : Placement) : List Event :=
  Snappy.ReadLength.RISCV64.site p.code 0 2 :: (List.range 9).map (frameSaveEvent p)

def headerTrace (p : Placement) : List Event :=
  prologueTrace p ++ frontTrace p ++ [Snappy.ReadLength.RISCV64.site p.code 42 4]

def sizingWindowTrace (p : Placement) : List Event :=
  capacityCallTrace p ++ sizingSuccessTrace p ++ outputGateTrace p

def startTrace (p : Placement) : List Event :=
  headerTrace p ++ scratchTrace p ++ sizingWindowTrace p

def knownRefusalTrace (p : Placement) : List Event :=
  headerTrace p ++
    (if 2 ^ 32 ≤ p.bytes.length then refusalTrace p true
     else scratchTrace p ++
       (if p.scratchCapacity < 32776 then refusalTrace p false else sizingWindowTrace p ++ refusalTrace p false))

theorem sizedFrameSaved (start : Invocation) : FrameSaved start (sizedFrame start) :=
  (frameSaved start).writeLocal (slot := 10) (by decide) (by decide) (BitVec.ofNat 64 (requiredCapacity start.place))

theorem refusalUntouchedOutput {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (failed : ¬ProducesOutput start.place) (cur : Cursor start) :
    UnchangedOutput start (start.withMachine cur.machine) := by
  intro a output
  exact cur.raw a (fun access => by
    rcases access with stack | metadata | body | scratch
    · exact separatedPoint (outputStackSeparate entry) output stack
    · exact failed metadata.1
    · exact failed body.1
    · have belongs := Snappy.GetUncompressedLength.RISCV64.containsSubregion (tableWithin entry scratch.1) scratch.2
      have pair := allocationPairs entry
      have apart := (List.pairwise_cons.mp (List.pairwise_cons.mp pair).2).1 start.place.scratch (by simp)
      exact separatedPoint apart output belongs)

theorem frontToGate {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) :
    ∃ finish : Cursor start, Path raw start.place (headerTrace start.place) start.machine finish.machine ∧
      finish.cpu = countGateCPU start ∧ finish.memory = frameMemory start 9 := by
  obtain ⟨framed, frames, cpu, mem⟩ := frameReplay entry
  obtain ⟨headers, seen, regs, same⟩ := front entry framed cpu
  obtain ⟨finish, gate, after, memory⟩ := countGate entry headers regs
  exact ⟨finish, ((Path.wrapper frames).append (Path.wrapper seen)).append (.next (.wrapper gate) (.done _)),
    after, memory.trans (same.trans mem)⟩

theorem acceptedSizing {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (count : acceptedCount start) (scratch : 32776 ≤ start.place.scratchCapacity) :
    ∃ after : Cursor start, Path raw start.place (startTrace start.place) start.machine after.machine ∧
      after.cpu.pc = start.place.code + (if start.place.outputCapacity < requiredCapacity start.place then 190#64 else 74#64) ∧
      SuccessRegisters start.place after.cpu ∧ Untouched start.view after.cpu ∧ after.memory = sizedFrame start := by
  obtain ⟨headers, head, firstCPU, headMem⟩ := frontToGate entry
  obtain ⟨workspace, scratchPath, workspaceCPU, workspaceMem⟩ := scratchGate entry headers firstCPU headMem count
  obtain ⟨required, sized, at64, regs, stableSize, memory⟩ := linkedSizing entry workspace workspaceCPU count scratch
  have sizedMemory : required.memory = sizedFrame start := by rw [memory, workspaceMem, headMem]; rfl
  obtain ⟨after, sizedGuard, endPC, kept, stableGate, guardMem⟩ := outputGate entry required at64 regs sizedMemory count
  change after.cpu.pc = start.place.code + (if start.place.outputCapacity < requiredCapacity start.place then 190#64 else 74#64) at endPC
  have stableStart : Untouched start.view workspace.cpu := by rw [workspaceCPU]; exact scratchGateStable start
  refine ⟨after, ?_, endPC, kept, (stableStart.trans stableSize).trans stableGate, guardMem.trans sizedMemory⟩
  unfold startTrace sizingWindowTrace
  simpa only [List.append_assoc] using (head.append (.wrapper scratchPath)).append (sized.append (.wrapper sizedGuard))

theorem readyForPrefix {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (okay : ProducesOutput start.place) :
    ∃ after : Cursor start, Path raw start.place (startTrace start.place) start.machine after.machine ∧
      after.cpu.pc = start.place.code + 74#64 ∧ SuccessRegisters start.place after.cpu ∧ Untouched start.view after.cpu ∧
      after.memory = sizedFrame start := by
  obtain ⟨after, path, pc, regs, kept, mem⟩ := acceptedSizing entry okay.1 okay.2.1
  exact ⟨after, path, by simpa only [ite_eq_right (Nat.not_lt.mpr okay.2.2)] using pc, regs, kept, mem⟩

theorem returnedABI {before after initial : CPU} (fixed : Untouched initial before)
    (restored : ∀ r : Reg, r ≠ 10#5 →
      after.reg r = if r = 2#5 ∨ r ∈ preservedWords then initial.reg r else before.reg r) :
    ∀ r, Encoder.Preserved r → after.reg r = initial.reg r := by
  intro r saved
  have decomposition : encoderABIClass r := encoderABIClass_of_preserved saved
  have r10 : r ≠ 10#5 := by
    intro equal
    subst r
    exact (by unfold Encoder.Preserved; decide : ¬Encoder.Preserved 10) saved
  rw [restored r r10]
  rcases decomposition with touched | stable
  · rw [ite_eq_left touched]
  · have notFrame : r ≠ 2#5 := stableApart stable (by decide : (2#5 : Reg) ∈ changedRegisters)
    rw [ite_eq_right (by simp [notFrame, stableNotSaved stable])]
    exact fixed r stable

theorem refusedRun {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (failed : ¬ProducesOutput start.place) :
    ∃ after : Cursor start, Path raw start.place (knownRefusalTrace start.place) start.machine after.machine ∧
      after.cpu.pc = start.view.reg 1 ∧
      after.cpu.reg 10 = (if 2 ^ 32 ≤ start.place.bytes.length then 3 else 1) ∧
      (∀ r, Encoder.Preserved r → after.cpu.reg r = start.view.reg r) ∧
      UnchangedOutput start (start.withMachine after.machine) := by
  by_cases count : acceptedCount start
  · by_cases scratch : start.place.scratchCapacity < 32776
    · obtain ⟨headers, head, cpu, mem⟩ := frontToGate entry
      obtain ⟨workspace, scratchPath, regs, same⟩ := scratchGate entry headers cpu mem count
      have pc190 : workspace.cpu.pc = start.place.code + 190#64 := by simp [regs, scratchGateCPU, scratch]
      have st : workspace.cpu.reg 2 = start.place.stackBase := by
        rw [regs]
        exact (scratchGateRegisters entry).1.stack
      have frame : FrameSaved start workspace.memory := by rw [same, mem]; exact frameSaved start
      obtain ⟨after, ret, returned, status, preserves, _⟩ := returnRefusal entry workspace false pc190 st frame
      refine ⟨after, ?_, returned, ?_, ?_, refusalUntouchedOutput entry failed after⟩
      · unfold knownRefusalTrace
        rw [ite_eq_right (Nat.not_le.mpr count), ite_eq_left scratch]
        exact head.append ((Path.wrapper scratchPath).append (Path.wrapper ret))
      · simpa [Nat.not_le.mpr count] using status
      · have fixed : Untouched start.view workspace.cpu := by rw [regs]; exact scratchGateStable start
        exact returnedABI fixed preserves
    · have out : start.place.outputCapacity < requiredCapacity start.place := by
        apply Nat.lt_of_not_ge
        intro checked
        exact failed ⟨count, Nat.le_of_not_gt scratch, checked⟩
      obtain ⟨checked, path, ready, regs, stable, memory⟩ := acceptedSizing entry count (Nat.le_of_not_gt scratch)
      have pc190 : checked.cpu.pc = start.place.code + 190#64 := by simpa only [out, ite_true] using ready
      obtain ⟨after, ret, pc, status, preserves, _⟩ := returnRefusal entry checked false pc190 regs.stack
        (memory.symm ▸ sizedFrameSaved start)
      refine ⟨after, ?_, pc, ?_, ?_, refusalUntouchedOutput entry failed after⟩
      · unfold knownRefusalTrace
        rw [ite_eq_right (Nat.not_le.mpr count), ite_eq_right scratch]
        simpa only [startTrace, List.append_assoc] using path.append (.wrapper ret)
      · simpa [Nat.not_le.mpr count] using status
      · exact returnedABI stable preserves
  · obtain ⟨headers, head, cpu, mem⟩ := frontToGate entry
    have pc194 : headers.cpu.pc = start.place.code + 194#64 := by simp [cpu, countGateCPU, count]
    have sp : headers.cpu.reg 2 = start.place.stackBase := by
      rw [cpu]
      exact (exposedRegisters entry).1
    obtain ⟨after, ret, pc, status, preserves, _⟩ := returnRefusal entry headers true pc194 sp (mem.symm ▸ frameSaved start)
    refine ⟨after, ?_, pc, ?_, ?_, refusalUntouchedOutput entry failed after⟩
    · unfold knownRefusalTrace
      rw [ite_eq_left (Nat.le_of_not_gt count)]
      exact head.append (.wrapper ret)
    · simpa [Nat.le_of_not_gt count] using status
    · have fixed : Untouched start.view headers.cpu := by rw [cpu]; exact countGateStable start
      exact returnedABI fixed preserves

end Snappy.Compress.RISCV64
