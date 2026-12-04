import SnappyProofs.FrameCompress.RISCV64GateReplay
import SnappyProofs.FrameCompress.RISCV64Restore
import SnappyProofs.FrameCompress.RISCV64Expected

noncomputable section

set_option maxRecDepth 18000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event)

def refusalTrace (p : Placement) : List Event :=
  Snappy.ReadLength.RISCV64.site p.code 438 2 :: returnTrace p

private theorem failureStatus : Linear 438 [.cLi 10 1] :=
  .step (reviewed 438) rfl rfl rfl rfl (.stop _)

theorem refuse_frame {s : Invocation} (entry : Entry rawImage s) (refused : Refused s) :
    ∃ after : Cursor s,
      Path s.place.code (capacityTrace s.place ++ refusalTrace s.place) s.machine after.machine ∧
      after.cpu.pc = s.view.reg 1 ∧ after.cpu.reg 10 = 1#64 ∧ after.cpu.reg 2 = s.view.reg 2 ∧
      (∀ r ∈ preservedWords, after.cpu.reg r = s.view.reg r) ∧
      FixedRegs s.view after.cpu ∧ after.memory = frameMemory s 9 := by
  obtain ⟨gate, prefixPath, branch, layout, held, gateMemory⟩ := establish_capacity entry
  have insufficient : ¬ProducesOutput s.place := by
    intro enough
    rcases refused with scratch | output
    · exact (Nat.not_le_of_lt scratch) enough.1
    · exact (Nat.not_le_of_lt output) enough.2
  have pc438 : gate.cpu.pc = s.place.code + 438#64 := by
    simpa only [ite_eq_right insufficient] using branch
  obtain ⟨status, setFailure, cpu, memory⟩ := failureStatus.replay entry gate pc438
  have pc440 : status.cpu.pc = s.place.code + 440#64 := by
    rw [cpu]
    change gate.cpu.pc + 2#64 = _
    rw [pc438, BitVec.add_assoc]
    rfl
  have stack : status.cpu.reg 2 = s.place.stack.base := by
    rw [cpu]
    exact layout.stack
  have bank : FrameSaved s status.memory := by
    rw [memory, gateMemory]
    exact frameSaved s
  obtain ⟨restored, restoredPath, pc458, restoredRegs, restoredMem⟩ := restoreFrame entry status pc440 stack bank
  have ra : restored.cpu.reg 1#5 = s.view.reg 1#5 := by
    rw [restoredRegs, ite_eq_left (by decide : (1#5 : Reg) ∈ preservedWords)]
  have sp : restored.cpu.reg 2#5 = s.place.stack.base := by
    rw [restoredRegs, ite_eq_right (by decide : (2#5 : Reg) ∉ preservedWords)]
    exact stack
  obtain ⟨after, returned, pc, regs, mem⟩ := returnToCaller entry restored pc458 sp ra
  refine ⟨after, prefixPath.append (setFailure.append (restoredPath.append returned)), pc, ?_, ?_, ?_, ?_,
    mem.trans (restoredMem.trans (memory.trans gateMemory))⟩
  · change after.cpu.reg 10#5 = 1#64
    rw [regs, ite_eq_right (by decide : (10#5 : Reg) ≠ 2#5), restoredRegs,
      ite_eq_right (by decide : (10#5 : Reg) ∉ preservedWords), cpu]
    rfl
  · change after.cpu.reg 2#5 = s.view.reg 2#5
    rw [regs, ite_eq_left rfl]
  · intro r member
    have distinct : r ≠ 2#5 := by
      intro same
      subst r
      exact (by decide : (2#5 : Reg) ∉ preservedWords) member
    rw [regs, ite_eq_right distinct, restoredRegs, ite_eq_left member]
  · intro r fixed
    have no2 := fixed.ne (by decide : ¬FixedReg 2#5)
    have no10 := fixed.ne (by decide : ¬FixedReg 10#5)
    have separate : r ∉ preservedWords := (by decide +kernel : ∀ r, FixedReg r → r ∉ preservedWords) r fixed
    rw [regs, ite_eq_right no2, restoredRegs, ite_eq_right separate, cpu]
    simpa [sequence, Operation.apply, Operation.destination, Operation.width, CPU.advance, CPU.reg, CPU.put, no10]
      using held r fixed

end Snappy.FrameCompress.RISCV64
