import SnappyProofs.FrameUncompress.RISCV64ReturnStatus
import SnappyProofs.FrameUncompress.RISCV64Expected

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event site)
open Snappy.UncompressBlock.RISCV64 (PreservedRegister)

def KeptOutsideFrame (start : Invocation) (cpu : CPU) : Prop :=
  ∀ r : Reg, PreservedRegister r → r ≠ 2 → r ∉ preservedWords → cpu.reg r = start.view.reg r

theorem keptOutsideEntry (start : Invocation) : KeptOutsideFrame start start.view := fun _ _ _ _ => rfl

theorem KeptOutsideFrame.update {start : Invocation} {before after : CPU} (old : KeptOutsideFrame start before)
    (keeps : ∀ r : Reg, PreservedRegister r → r ≠ 2 → r ∉ preservedWords → after.reg r = before.reg r) :
    KeptOutsideFrame start after := fun r h sp sav => (keeps r h sp sav).trans (old r h sp sav)

structure Exited (start : Invocation) (before after : Cursor start) : Prop where
  pc : after.cpu.pc = start.view.reg 1
  abi : ∀ r, PreservedRegister r → after.cpu.reg r = start.view.reg r
  status : after.cpu.reg 10 = before.cpu.reg 10
  memory : after.memory = before.memory

theorem exitReplay {start : Invocation} (entry : Entry start) (before : Cursor start)
    (phase : before.cpu.pc = start.place.code + 476#64) (sp : before.cpu.reg 2 = start.place.stack)
    (stack : FrameSaved start before.memory) (untouched : KeptOutsideFrame start before.cpu) :
    ∃ after : Cursor start, Path start.place.code (returnTrace start.place) before.machine after.machine ∧
      Exited start before after := by
  obtain ⟨restored, steps, pc, regs, memory⟩ := restoreFrame entry before phase sp stack
  have stackAddr : restored.cpu.reg 2#5 = start.place.stack := by
    rw [regs 2#5, ite_eq_right (by decide : (2#5 : Reg) ∉ preservedWords)]
    exact sp
  have returnAddr : restored.cpu.reg 1#5 = start.view.reg 1#5 :=
    (regs 1#5).trans (ite_eq_left (by decide : (1#5 : Reg) ∈ preservedWords))
  obtain ⟨after, tail, ret, kept, mem⟩ := returnToCaller entry restored pc stackAddr returnAddr
  refine ⟨after, steps.append tail, ⟨ret, ?_, ?_, mem.trans memory⟩⟩
  · intro r valid
    rw [kept r]
    by_cases rsp : r = 2#5
    · subst r
      rw [ite_eq_left rfl]
    · rw [ite_eq_right rsp, regs r]
      by_cases slot : r ∈ preservedWords
      · rw [ite_eq_left slot]
      · rw [ite_eq_right slot]
        exact untouched r valid rsp slot
  · change after.cpu.reg 10#5 = before.cpu.reg 10#5
    rw [kept 10#5, ite_eq_right (by decide : (10#5 : Reg) ≠ 2#5), regs 10#5,
      ite_eq_right (by decide : (10#5 : Reg) ∉ preservedWords)]

end Snappy.FrameUncompress.RISCV64
