import SnappyProofs.FrameUncompress.RISCV64Capacity
import SnappyProofs.FrameUncompress.RISCV64HeaderRows

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event site)

theorem addRow {start : Invocation} (entry : Entry start) (before : Cursor start) {offset : Nat}
    (destination left right : Reg) (row : AtRow offset 4 (.RTYPE (.Regidx right, .Regidx left, .Regidx destination, .ADD)))
    (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 offset) :
    ∃ after : Cursor start, Retires start.place.code (site start.place.code offset 4) before.machine after.machine ∧
      after.cpu = (before.cpu.put destination (before.cpu.reg left + before.cpu.reg right)).advance 4 ∧
      after.memory = before.memory := by
  have native : RegisterRetires before.machine 4 (.RTYPE (.Regidx right, .Regidx left, .Regidx destination, .ADD))
      ((before.cpu.put destination (before.cpu.reg left + before.cpu.reg right)).advance 4) := by
    apply retire_register_write _ _ before.registers
    exact run_RTYPE _ before.cpu (before.registers.next (before.cpu.advance 4).pc) destination left right .ADD
  exact registerRow entry before row pc native rfl

structure HeaderLoop (start : Invocation) (cpu : CPU) (used produced : Nat) : Prop where
  pc : cpu.pc = start.place.code + 62#64
  stack : cpu.reg 2 = start.place.stack
  data : cpu.reg 9 = start.place.data
  size : (cpu.reg 18).toNat = start.place.bytes.size
  wanted : (cpu.reg 19).toNat = start.place.length
  output : cpu.reg 20 = start.place.output
  consumed : cpu.reg 21 = start.place.consumed
  usedWord : cpu.reg 22 = BitVec.ofNat 64 used
  usedValue : (cpu.reg 22).toNat = used
  producedValue : (cpu.reg 23).toNat = produced
  inputBound : used ≤ start.place.bytes.size
  outputBound : produced ≤ start.place.length

def gateTrace (p : Placement) (used produced : Nat) : List Event :=
  [site p.code 62 4] ++
    if produced = p.length then [] else
      [site p.code 66 4, site p.code 70 2, site p.code 72 4] ++
        if p.bytes.size < used + 4 then [] else [site p.code 76 4]

def gateTarget (p : Placement) (used produced : Nat) : Addr :=
  p.code + (if produced = p.length then 428#64 else if p.bytes.size < used + 4 then 470#64 else 80#64)

private theorem gateRows :
    AtRow 62 4 (.BTYPE (366, .Regidx 19, .Regidx 23, .BGEU)) ∧
    AtRow 66 4 (.RTYPE (.Regidx 22, .Regidx 18, .Regidx 5, .SUB)) ∧
    AtRow 70 2 (.C_LI (4, .Regidx 6)) ∧
    AtRow 72 4 (.BTYPE (398, .Regidx 6, .Regidx 5, .BLTU)) ∧
    AtRow 76 4 (.RTYPE (.Regidx 22, .Regidx 9, .Regidx 7, .ADD)) := by
  repeat' apply And.intro
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩

private theorem advanceReg (s : CPU) (width : Nat) (r : Reg) : (s.advance width).reg r = s.reg r := rfl

structure GateResult (start : Invocation) (before final : CPU) (used produced : Nat) : Prop where
  atTarget : final.pc = gateTarget start.place used produced
  provided : produced < start.place.length → used + 4 ≤ start.place.bytes.size →
    final.reg 7 = start.place.data + BitVec.ofNat 64 used
  preserved : ∀ r : Reg, r ≠ 5 → r ≠ 6 → r ≠ 7 → final.reg r = before.reg r

set_option maxRecDepth 26000 in
set_option maxHeartbeats 9000000 in
theorem gateReplay {start : Invocation} (entry : Entry start) (before : Cursor start) {used produced : Nat}
    (ready : HeaderLoop start before.cpu used produced) :
    ∃ final : Cursor start, Path start.place.code (gateTrace start.place used produced) before.machine final.machine ∧
      GateResult start before.cpu final.cpu used produced ∧ final.memory = before.memory := by
  obtain ⟨r0, r1, r2, r3, r4⟩ := gateRows
  obtain ⟨a, p0, aCpu, aMem⟩ := branchRow entry before 23 19 366 .BGEU r0 ready.pc
    (target := 428) (by decide +kernel) (by decide)
  have aReg (r : Reg) : a.cpu.reg r = before.cpu.reg r := by rw [aCpu]; rfl
  have first : branchTaken .BGEU (before.cpu.reg 23) (before.cpu.reg 19) =
      decide (produced = start.place.length) := by
    rw [branchTaken, ready.wanted, ready.producedValue]
    have bound := ready.outputBound
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)
  by_cases done : produced = start.place.length
  · have atEnd : a.cpu.pc = gateTarget start.place used produced := by
      rw [aCpu]
      change start.place.code + BitVec.ofNat 64 (if branchTaken .BGEU (before.cpu.reg 23) (before.cpu.reg 19)
        then 428 else 66) = _
      rw [first]
      simp [gateTarget, done]
    exact ⟨a, by simpa only [gateTrace, done, ite_true, List.append_nil] using Path.step p0 (.done _),
      ⟨atEnd, fun still _ => False.elim (by omega), fun r _ _ _ => aReg r⟩, aMem⟩
  · have aPC : a.cpu.pc = start.place.code + 66#64 := by
      rw [aCpu]
      change start.place.code + BitVec.ofNat 64 (if branchTaken .BGEU (before.cpu.reg 23) (before.cpu.reg 19)
        then 428 else 66) = _
      rw [first]
      simp [done]
    obtain ⟨b, p1, bCpu, bMem⟩ := subRow entry a 5 18 22 r1 aPC
    have bPC : b.cpu.pc = start.place.code + 70#64 :=
      advancedPC (offset := 66) (width := 4) aPC (congrArg CPU.pc bCpu)
    obtain ⟨c, p2, cCpu, cMem⟩ := liRow entry b 6 4 r2 bPC
    have cPC : c.cpu.pc = start.place.code + 72#64 :=
      advancedPC (offset := 70) (width := 2) bPC (congrArg CPU.pc cCpu)
    have slack : (c.cpu.reg 5).toNat = start.place.bytes.size - used := by
      rw [cCpu, advanceReg, reg_put]
      simp only [BitVec.reduceEq, ↓reduceIte]
      rw [bCpu, advanceReg, reg_put]
      simp only [BitVec.reduceEq, ↓reduceIte]
      have enough : before.cpu.reg 22 ≤ before.cpu.reg 18 := by
        change (before.cpu.reg 22).toNat ≤ (before.cpu.reg 18).toNat
        rw [ready.size, ready.usedValue]
        exact ready.inputBound
      rw [aReg, aReg, BitVec.toNat_sub_of_le enough, ready.size, ready.usedValue]
    have four : c.cpu.reg 6 = 4#64 := by rw [cCpu]; rfl
    have second : branchTaken .BLTU (c.cpu.reg 5) (c.cpu.reg 6) =
        decide (start.place.bytes.size < used + 4) := by
      rw [branchTaken, slack, four]
      have bound := ready.inputBound
      exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; change (_ < 4) ↔ _; omega)
    obtain ⟨d, p3, dCpu, dMem⟩ := branchRow entry c 5 6 398 .BLTU r3 cPC
      (target := 470) (by decide +kernel) (by decide)
    have dReg (r : Reg) : d.cpu.reg r = c.cpu.reg r := by rw [dCpu]; rfl
    have stable (r : Reg) (ne5 : r ≠ 5) (ne6 : r ≠ 6) : d.cpu.reg r = before.cpu.reg r := by
      by_cases zero : r = 0
      · rw [zero, reg_zero, reg_zero]
      · rw [dReg, cCpu, advanceReg, reg_put, ite_eq_right zero, ite_eq_right ne6,
          bCpu, advanceReg, reg_put, ite_eq_right zero, ite_eq_right ne5, aReg]
    have beforeParse : Path start.place.code _ before.machine d.machine :=
      Path.step p0 (Path.step p1 (Path.step p2 (Path.step p3 (.done _))))
    by_cases short : start.place.bytes.size < used + 4
    · have atError : d.cpu.pc = gateTarget start.place used produced := by
        rw [dCpu]
        change start.place.code + BitVec.ofNat 64 (if branchTaken .BLTU (c.cpu.reg 5) (c.cpu.reg 6)
          then 470 else 76) = _
        rw [second]
        simp [gateTarget, done, short]
      exact ⟨d, by simpa only [gateTrace, done, short, ite_false, ite_true, List.cons_append, List.nil_append] using beforeParse,
        ⟨atError, fun _ inRange => False.elim (by omega), fun r ne5 ne6 _ => stable r ne5 ne6⟩,
        dMem.trans (cMem.trans (bMem.trans aMem))⟩
    · have dPC : d.cpu.pc = start.place.code + 76#64 := by
        rw [dCpu]
        change start.place.code + BitVec.ofNat 64 (if branchTaken .BLTU (c.cpu.reg 5) (c.cpu.reg 6) then 470 else 76) = _
        rw [second]
        simp [short]
      obtain ⟨e, p4, eCpu, eMem⟩ := addRow entry d 7 9 22 r4 dPC
      have ePC : e.cpu.pc = start.place.code + 80#64 :=
        advancedPC (offset := 76) (width := 4) dPC (congrArg CPU.pc eCpu)
      have pointer : e.cpu.reg 7 = start.place.data + BitVec.ofNat 64 used := by
        rw [eCpu, advanceReg, reg_put]
        simp only [BitVec.reduceEq, ↓reduceIte]
        rw [stable 9 (by decide) (by decide), stable 22 (by decide) (by decide), ready.data, ready.usedWord]
      refine ⟨e, ?_, ⟨by simpa only [gateTarget, done, short, ite_false] using ePC, fun _ _ => pointer, ?_⟩,
        eMem.trans (dMem.trans (cMem.trans (bMem.trans aMem)))⟩
      · simpa only [gateTrace, done, short, ite_false, List.cons_append, List.nil_append] using
          beforeParse.append (Path.step p4 (.done _))
      · intro r ne5 ne6 ne7
        by_cases zero : r = 0
        · rw [zero, reg_zero, reg_zero]
        · rw [eCpu, advanceReg, reg_put, ite_eq_right zero, ite_eq_right ne7, stable r ne5 ne6]

end Snappy.FrameUncompress.RISCV64
