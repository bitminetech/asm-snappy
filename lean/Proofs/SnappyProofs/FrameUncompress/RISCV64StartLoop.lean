import SnappyProofs.FrameUncompress.RISCV64HeaderGate

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (site)

private theorem startRows : AtRow 58 2 (.C_LI (0, .Regidx 22)) ∧ AtRow 60 2 (.C_LI (0, .Regidx 23)) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem advanceReg (s : CPU) (n : Nat) (reg : Reg) : (s.advance n).reg reg = s.reg reg := rfl

theorem acceptedLoop {start : Invocation} (entry : Entry start) (begin ready : Cursor start)
    (args : Arguments start begin.cpu) (pc : ready.cpu.pc = capacityPC start.place)
    (kept : ∀ r : Reg, r ≠ 5 → r ≠ 6 → ready.cpu.reg r = begin.cpu.reg r)
    (enough : 24 + start.place.length ≤ start.place.capacity) :
    ∃ final : Cursor start, Path start.place.code [site start.place.code 58 2, site start.place.code 60 2]
      ready.machine final.machine ∧ HeaderLoop start final.cpu 0 0 ∧ final.memory = ready.memory ∧
      ∀ r : Reg, r ≠ 22 → r ≠ 23 → final.cpu.reg r = ready.cpu.reg r := by
  have readyPC : ready.cpu.pc = start.place.code + 58#64 := by
    unfold capacityPC at pc
    rwa [ite_eq_right (by omega : ¬start.place.capacity < 24 + start.place.length)] at pc
  obtain ⟨a, step0, aCpu, aMem⟩ := liRow entry ready 22 0 startRows.1 readyPC
  have aPC : a.cpu.pc = start.place.code + 60#64 :=
    advancedPC (offset := 58) (width := 2) readyPC (congrArg CPU.pc aCpu)
  obtain ⟨b, step1, bCpu, bMem⟩ := liRow entry a 23 0 startRows.2 aPC
  have bPC : b.cpu.pc = start.place.code + 62#64 :=
    advancedPC (offset := 60) (width := 2) aPC (congrArg CPU.pc bCpu)
  have aReg (r : Reg) (ne : r ≠ 22) : a.cpu.reg r = ready.cpu.reg r := by
    by_cases zero : r = 0
    · rw [zero, reg_zero, reg_zero]
    · rw [aCpu, advanceReg, reg_put, ite_eq_right zero, ite_eq_right ne]
  have bReg (r : Reg) (ne : r ≠ 23) : b.cpu.reg r = a.cpu.reg r := by
    by_cases zero : r = 0
    · rw [zero, reg_zero, reg_zero]
    · rw [bCpu, advanceReg, reg_put, ite_eq_right zero, ite_eq_right ne]
  have same (r : Reg) (h5 : r ≠ 5) (h6 : r ≠ 6) (h22 : r ≠ 22) (h23 : r ≠ 23) :
      b.cpu.reg r = begin.cpu.reg r := (bReg r h23).trans ((aReg r h22).trans (kept r h5 h6))
  have src : b.cpu.reg 22 = 0#64 := by
    rw [bReg 22 (by decide), aCpu]
    rfl
  have count : b.cpu.reg 23 = 0#64 := by rw [bCpu]; rfl
  refine ⟨b, .step step0 (.step step1 (.done _)), ⟨bPC, ?_, ?_, ?_, ?_, ?_, ?_, src, ?_, ?_, Nat.zero_le _, Nat.zero_le _⟩,
    bMem.trans aMem, fun r h22 h23 => (bReg r h23).trans (aReg r h22)⟩
  · exact (same 2 (by decide) (by decide) (by decide) (by decide)).trans args.stack
  · exact (same 9 (by decide) (by decide) (by decide) (by decide)).trans args.data
  · rw [same 18 (by decide) (by decide) (by decide) (by decide)]
    exact args.count
  · rw [same 19 (by decide) (by decide) (by decide) (by decide)]
    exact args.target
  · exact (same 20 (by decide) (by decide) (by decide) (by decide)).trans args.output
  · exact (same 21 (by decide) (by decide) (by decide) (by decide)).trans args.consumed
  · rw [src]
    rfl
  · rw [count]
    rfl

end Snappy.FrameUncompress.RISCV64
