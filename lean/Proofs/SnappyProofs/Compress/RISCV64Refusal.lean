import SnappyProofs.Compress.RISCV64Restore

noncomputable section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Snappy.Compress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)

def refusalTrace (p : Placement) (tooLarge : Bool) : List Event :=
  (if tooLarge then [Snappy.ReadLength.RISCV64.site p.code 194 2] else
    [Snappy.ReadLength.RISCV64.site p.code 190 2, Snappy.ReadLength.RISCV64.site p.code 192 2]) ++ returnTrace p

theorem refusalStatus {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (cur : Cursor start) (tooLarge : Bool)
    (placed : cur.cpu.pc = start.place.code + (if tooLarge then 194 else 190)) :
    ∃ after : Cursor start, Encoder.Path wrapperImage start.place.code
      (if tooLarge then [Snappy.ReadLength.RISCV64.site start.place.code 194 2] else
        [Snappy.ReadLength.RISCV64.site start.place.code 190 2, Snappy.ReadLength.RISCV64.site start.place.code 192 2])
      cur.machine after.machine ∧ after.cpu.pc = start.place.code + 196#64 ∧
      (∀ r : Reg, after.cpu.reg r = if r = 10#5 then (if tooLarge then 3 else 1) else cur.cpu.reg r) ∧
      after.memory = cur.memory := by
  cases tooLarge
  · have pc190 : cur.cpu.pc = start.place.code + 190#64 := placed
    obtain ⟨flag, step190, flagCPU, flagMem⟩ := registerAt entry cur (site := reviewed 190) rfl rfl pc190
      rfl rfl rfl (retire_C_LI cur.machine cur.cpu cur.registers 10 1)
    have pc192 : flag.cpu.pc = start.place.code + 192#64 := by
      simp [flagCPU, CPU.advance, CPU.put, pc190, BitVec.add_assoc]
    have target : flag.cpu.pc + (4 : BitVec 21).signExtend 64 = start.place.code + 196#64 := by
      rw [pc192, BitVec.add_assoc]
      rfl
    obtain ⟨after, step192, afterCPU, afterMem⟩ := registerAt entry flag (site := reviewed 192)
      rfl rfl pc192 rfl rfl rfl (jumpRegisters entry flag 2 4 rfl (evenPC entry target (by decide)))
    refine ⟨after, .next step190 (.next step192 (.done _)), ?_, ?_, afterMem.trans flagMem⟩
    · rw [afterCPU]
      exact target
    · intro r
      by_cases zero : r = 0#5
      · subst r
        rfl
      · simp [afterCPU, flagCPU, CPU.advance, CPU.put, CPU.reg, zero]
  · have pc194 : cur.cpu.pc = start.place.code + 194#64 := placed
    obtain ⟨after, step194, afterCPU, afterMem⟩ := registerAt entry cur (site := reviewed 194) rfl rfl pc194
      rfl rfl rfl (retire_C_LI cur.machine cur.cpu cur.registers 10 3)
    refine ⟨after, .next step194 (.done _), ?_, ?_, afterMem⟩
    · simp [afterCPU, CPU.advance, CPU.put, pc194, BitVec.add_assoc]
    · intro r
      by_cases zero : r = 0#5
      · subst r
        rfl
      · simp [afterCPU, CPU.advance, CPU.put, CPU.reg, zero]

theorem returnRefusal {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (tooLarge : Bool) (placed : cur.cpu.pc = start.place.code + (if tooLarge then 194 else 190))
    (stack : cur.cpu.reg 2 = start.place.stackBase) (saved : FrameSaved start cur.memory) :
    ∃ after : Cursor start, Encoder.Path wrapperImage start.place.code (refusalTrace start.place tooLarge)
      cur.machine after.machine ∧ after.cpu.pc = start.view.reg 1 ∧
      after.cpu.reg 10 = (if tooLarge then 3 else 1) ∧
      (∀ r : Reg, r ≠ 10#5 → after.cpu.reg r =
        if r = 2#5 ∨ r ∈ preservedWords then start.view.reg r else cur.cpu.reg r) ∧ after.memory = cur.memory := by
  obtain ⟨status, statusPath, statusPC, statusRegs, statusMem⟩ := refusalStatus entry cur tooLarge placed
  have sp : status.cpu.reg 2#5 = start.place.stack.base := by
    rw [statusRegs, ite_eq_right (by decide : (2#5 : Reg) ≠ 10#5)]
    exact stack
  obtain ⟨restored, loads, restorePC, restoreRegs, restoreMem⟩ :=
    restoreFrame entry status statusPC sp (statusMem.symm ▸ saved)
  have restoreStack : restored.cpu.reg 2#5 = start.place.stack.base := by
    rw [restoreRegs, ite_eq_right (by decide : (2#5 : Reg) ∉ preservedWords)]
    exact sp
  have ra : restored.cpu.reg 1#5 = start.view.reg 1#5 := by
    rw [restoreRegs, ite_eq_left (by decide : (1#5 : Reg) ∈ preservedWords)]
  obtain ⟨final, tail, returned, finishReg, finishMem⟩ :=
    returnToCaller entry restored restorePC restoreStack ra
  refine ⟨final, statusPath.append (loads.append tail), returned, ?_, ?_,
    finishMem.trans (restoreMem.trans statusMem)⟩
  · change final.cpu.reg 10#5 = _
    rw [finishReg, ite_eq_right (by decide : (10#5 : Reg) ≠ 2#5), restoreRegs,
      ite_eq_right (by decide : (10#5 : Reg) ∉ preservedWords), statusRegs, ite_eq_left rfl]
  · intro r notStatus
    rw [finishReg]
    by_cases stackPtr : r = 2#5
    · subst r
      simp
    · rw [ite_eq_right stackPtr, restoreRegs, statusRegs, ite_eq_right notStatus]
      simp [stackPtr]

end Snappy.Compress.RISCV64
