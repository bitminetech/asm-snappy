import SnappyProofs.FrameUncompress.RISCV64ChecksumWord
import SnappyProofs.FrameUncompress.RISCV64StackRows
import SnappyProofs.FrameUncompress.RISCV64TagGate
import SnappyProofs.FrameUncompress.RISCV64RawIteration

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event site)

def dataGateTrace (p : Placement) : List Event :=
  [site p.code 198 2 [⟨.write, stackSlot p 14, 8⟩], site p.code 200 2, site p.code 202 4,
   site p.code 206 4, site p.code 210 4]

structure DataGateResult (start : Invocation) (before after : Cursor start) : Prop where
  pc : after.cpu.pc = start.place.code + BitVec.ofNat 64 (if before.cpu.reg 28 = 0#64 then 256 else 214)
  payload : after.cpu.reg 7 = before.cpu.reg 7 + 4#64
  payloadLength : after.cpu.reg 30 = before.cpu.reg 24 - 4#64
  quota : after.cpu.reg 31 = before.cpu.reg 19 - before.cpu.reg 23
  registers : ∀ r : Reg, r ≠ 7 → r ≠ 30 → r ≠ 31 → after.cpu.reg r = before.cpu.reg r
  memory : after.memory = before.memory.write64 (stackSlot start.place 14) (before.cpu.reg 29)

private theorem regAdvance (cpu : CPU) (width : Nat) (r : Reg) : (cpu.advance width).reg r = cpu.reg r := rfl

private theorem regPutOther (cpu : CPU) (r dst : Reg) (value : Addr) (different : r ≠ dst) :
    (cpu.put dst value).reg r = cpu.reg r := by
  rw [reg_put, ite_eq_right different]
  split
  · rename_i zero
    subst r
    exact (reg_zero cpu).symm
  · rfl

set_option maxRecDepth 4096 in
theorem dataGateReplay {start : Invocation} (entry : Entry start) (before : Cursor start)
    (pc : before.cpu.pc = start.place.code + 198#64) (sp : before.cpu.reg 2 = start.place.stack) :
    ∃ after : Cursor start, Path start.place.code (dataGateTrace start.place) before.machine after.machine ∧
      DataGateResult start before after := by
  let r0 : AtRow 198 2 (.C_SDSP (14, .Regidx 29)) := ⟨rfl, rfl, rfl, rfl⟩
  let r1 : AtRow 200 2 (.C_ADDI (4, .Regidx 7)) := ⟨rfl, rfl, rfl, rfl⟩
  let r2 : AtRow 202 4 (.ITYPE (-4, .Regidx 24, .Regidx 30, .ADDI)) := ⟨rfl, rfl, rfl, rfl⟩
  let r3 : AtRow 206 4 (.RTYPE (.Regidx 23, .Regidx 19, .Regidx 31, .SUB)) := ⟨rfl, rfl, rfl, rfl⟩
  let r4 : AtRow 210 4 (.BTYPE (46, .Regidx 0, .Regidx 28, .BEQ)) := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨addr, range, aligned⟩ := stackRowAddress entry before.cpu sp 14
  have frame : start.place.frame ∈ start.place.mutable := by simp [Placement.mutable]
  obtain ⟨a, e0, v0, m0⟩ := storeStackRow entry before 14 29 r0 pc (by decide) frame
    (stackSlot start.place 14) addr range aligned
  have apc : a.cpu.pc = start.place.code + 200#64 := advancedPC (offset := 198) (width := 2) pc (by rw [v0]; rfl)
  obtain ⟨b, e1, v1, m1⟩ := compressedAddRow entry a 7 4 r1 apc
  have bpc : b.cpu.pc = start.place.code + 202#64 := advancedPC (offset := 200) (width := 2) apc (by rw [v1]; rfl)
  obtain ⟨c, e2, v2, m2⟩ := addImmediateRow entry b 30 24 (-4) r2 bpc
  have cpc : c.cpu.pc = start.place.code + 206#64 := advancedPC (offset := 202) (width := 4) bpc (by rw [v2]; rfl)
  obtain ⟨d, e3, v3, m3⟩ := subRow entry c 31 19 23 r3 cpc
  have dpc : d.cpu.pc = start.place.code + 210#64 := advancedPC (offset := 206) (width := 4) cpc (by rw [v3]; rfl)
  have aReg (r : Reg) : a.cpu.reg r = before.cpu.reg r := by rw [v0]; rfl
  have bReg (r : Reg) (h : r ≠ 7) : b.cpu.reg r = before.cpu.reg r := by
    rw [v1, regAdvance, regPutOther _ _ _ _ h, aReg]
  have cReg (r : Reg) (h : r ≠ 7) (h' : r ≠ 30) : c.cpu.reg r = before.cpu.reg r := by
    rw [v2, regAdvance, regPutOther _ _ _ _ h', bReg r h]
  have dReg (r : Reg) (h : r ≠ 7) (h' : r ≠ 30) (h'' : r ≠ 31) : d.cpu.reg r = before.cpu.reg r := by
    rw [v3, regAdvance, regPutOther _ _ _ _ h'', cReg r h h']
  obtain ⟨after, e4, v4, m4⟩ := branchRow entry d 28 0 46 .BEQ r4 dpc (target := 256) (by decide +kernel) (by decide)
  refine ⟨after, Path.step e0 (Path.step e1 (Path.step e2 (Path.step e3 (Path.step e4 (.done _))))),
    ⟨?_, ?_, ?_, ?_, ?_, m4.trans (m3.trans (m2.trans (m1.trans m0)))⟩⟩
  · rw [v4]
    change start.place.code + BitVec.ofNat 64 (if d.cpu.reg 28 == d.cpu.reg 0 then 256 else 214) = _
    rw [dReg 28 (by decide) (by decide) (by decide), reg_zero]
    by_cases zero : before.cpu.reg 28 = 0#64
    · rw [zero]
      rfl
    · have nz : (before.cpu.reg 28 == (0 : Addr)) = false := beq_eq_false_iff_ne.mpr zero
      rw [nz]
      rw [ite_eq_right zero]
      rfl
  · rw [v4]
    change d.cpu.reg 7 = _
    rw [v3, regAdvance, regPutOther _ _ _ _ (by decide), v2, regAdvance, regPutOther _ _ _ _ (by decide), v1]
    change a.cpu.reg 7 + 4#64 = _
    rw [aReg]
  · rw [v4]
    change d.cpu.reg 30 = _
    rw [v3, regAdvance, regPutOther _ _ _ _ (by decide), v2]
    change b.cpu.reg 24 + (-4#64) = _
    rw [bReg 24 (by decide)]
    bv_omega
  · rw [v4]
    change d.cpu.reg 31 = _
    rw [v3]
    change c.cpu.reg 19 - c.cpu.reg 23 = _
    rw [cReg 19 (by decide) (by decide), cReg 23 (by decide) (by decide)]
  · intro r h1 h2 h3
    rw [v4]
    exact dReg r h1 h2 h3

end Snappy.FrameUncompress.RISCV64
