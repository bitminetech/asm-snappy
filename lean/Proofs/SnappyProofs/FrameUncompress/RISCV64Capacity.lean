import SnappyProofs.FrameUncompress.RISCV64Begin
import SnappyProofs.FrameUncompress.RISCV64LocalControl

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event site)

def capacityEvents (p : Placement) : List Event :=
  [site p.code 44 2, site p.code 46 4] ++
    if p.capacity < 24 then [] else [site p.code 50 4, site p.code 54 4]

def capacityPC (p : Placement) : Addr :=
  p.code + (if p.capacity < 24 + p.length then 450#64 else 58#64)

private theorem capacityRows :
    AtRow 44 2 (.C_LI (24, .Regidx 6)) ∧
    AtRow 46 4 (.BTYPE (404, .Regidx 6, .Regidx 5, .BLTU)) ∧
    AtRow 50 4 (.RTYPE (.Regidx 6, .Regidx 5, .Regidx 5, .SUB)) ∧
    AtRow 54 4 (.BTYPE (396, .Regidx 19, .Regidx 5, .BLTU)) := by
  repeat' apply And.intro
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩

private theorem advanceReg (cpu : CPU) (n : Nat) (r : Reg) : (cpu.advance n).reg r = cpu.reg r := rfl

private theorem capacityCondition {cap width : Addr} (enoughHeader : 24 ≤ cap.toNat) :
    (cap - 24#64).toNat < width.toNat ↔ cap.toNat < 24 + width.toNat := by
  rw [BitVec.toNat_sub_of_le (show (24#64).toNat ≤ cap.toNat from enoughHeader)]
  change cap.toNat - 24 < width.toNat ↔ _
  omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem capacityReplay {start : Invocation} (entry : Entry start) (before : Cursor start)
    (args : Arguments start before.cpu) :
    ∃ final : Cursor start, Path start.place.code (capacityEvents start.place) before.machine final.machine ∧
      final.cpu.pc = capacityPC start.place ∧ final.memory = before.memory ∧
      ∀ reg : Reg, reg ≠ 5 → reg ≠ 6 → final.cpu.reg reg = before.cpu.reg reg := by
  obtain ⟨c0, c1, c2, c3⟩ := capacityRows
  obtain ⟨a, p0, aCpu, aMem⟩ := liRow entry before 6 24 c0 args.counter
  have atA : a.cpu.pc = start.place.code + 46#64 :=
    advancedPC (offset := 44) (width := 2) args.counter (congrArg CPU.pc aCpu)
  have cap : (a.cpu.reg 5).toNat = start.place.capacity := by
    rw [aCpu]
    simpa only [advanceReg, reg_put, BitVec.reduceEq, ↓reduceIte] using args.capacity
  have header : a.cpu.reg 6 = 24#64 := by
    rw [aCpu]
    rfl
  have test : branchTaken .BLTU (a.cpu.reg 5) (a.cpu.reg 6) = decide (start.place.capacity < 24) := by
    simp only [branchTaken, cap, header]
    rfl
  obtain ⟨b, p1, bCpu, bMem⟩ := branchRow entry a 5 6 404 .BLTU c1 atA
    (target := 450) (by decide +kernel) (by decide)
  have bRegs (r : Reg) : b.cpu.reg r = a.cpu.reg r := by rw [bCpu]; rfl
  have aRegs (r : Reg) (kept : r ≠ 6) : a.cpu.reg r = before.cpu.reg r := by
    by_cases zero : r = 0
    · rw [zero, reg_zero, reg_zero]
    · rw [aCpu, advanceReg, reg_put, ite_eq_right zero, ite_eq_right kept]
  by_cases small : start.place.capacity < 24
  · have refuse : start.place.capacity < 24 + start.place.length := by omega
    refine ⟨b, ?_, ?_, bMem.trans aMem, ?_⟩
    · simpa only [capacityEvents, small, ite_true, List.append_nil] using
        Path.step p0 (Path.step p1 (.done _))
    · rw [bCpu]
      change start.place.code + BitVec.ofNat 64 (if branchTaken .BLTU (a.cpu.reg 5) (a.cpu.reg 6) then 450 else 50) = _
      rw [test]
      simp [small, refuse, capacityPC]
    · intro r ne5 ne6
      exact (bRegs r).trans (aRegs r ne6)
  · have atB : b.cpu.pc = start.place.code + 50#64 := by
      rw [bCpu]
      change start.place.code + BitVec.ofNat 64 (if branchTaken .BLTU (a.cpu.reg 5) (a.cpu.reg 6) then 450 else 50) = _
      rw [test]
      simp [small]
    obtain ⟨c, p2, cCpu, cMem⟩ := subRow entry b 5 5 6 c2 atB
    have atC : c.cpu.pc = start.place.code + 54#64 :=
      advancedPC (offset := 50) (width := 4) atB (congrArg CPU.pc cCpu)
    have capped : c.cpu.reg 5 = before.cpu.reg 5 - 24#64 := by
      rw [cCpu, advanceReg, reg_put]
      simp only [BitVec.reduceEq, ↓reduceIte]
      rw [bRegs, bRegs, aRegs 5 (by decide), header]
    have needed : (c.cpu.reg 19).toNat = start.place.length := by
      rw [cCpu, advanceReg, reg_put]
      simp only [BitVec.reduceEq, ↓reduceIte]
      rw [bRegs, aRegs 19 (by decide)]
      exact args.target
    have test2 : branchTaken .BLTU (c.cpu.reg 5) (c.cpu.reg 19) =
        decide (start.place.capacity < 24 + start.place.length) := by
      simp only [branchTaken, capped, needed]
      have enough : 24 ≤ (before.cpu.reg 5).toNat := by rw [args.capacity]; omega
      have arithmetic := capacityCondition (cap := before.cpu.reg 5) (width := c.cpu.reg 19) enough
      rw [args.capacity, needed] at arithmetic
      exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using arithmetic)
    obtain ⟨d, p3, dCpu, dMem⟩ := branchRow entry c 5 19 396 .BLTU c3 atC
      (target := 450) (by decide +kernel) (by decide)
    refine ⟨d, ?_, ?_, dMem.trans (cMem.trans (bMem.trans aMem)), ?_⟩
    · simpa only [capacityEvents, small, ite_false, List.cons_append, List.nil_append] using
        Path.step p0 (Path.step p1 (Path.step p2 (Path.step p3 (.done _))))
    · rw [dCpu]
      unfold capacityPC
      change start.place.code + BitVec.ofNat 64 (if branchTaken .BLTU _ _ then 450 else 54 + 4) = _
      rw [test2]
      split <;> simp_all
    · intro r ne5 ne6
      have dRegs : d.cpu.reg r = c.cpu.reg r := by rw [dCpu]; rfl
      rw [dRegs, cCpu, advanceReg]
      by_cases zero : r = 0
      · rw [zero, reg_zero, reg_zero]
      · rw [reg_put, ite_eq_right zero, ite_eq_right ne5, bRegs, aRegs r ne6]

end Snappy.FrameUncompress.RISCV64
