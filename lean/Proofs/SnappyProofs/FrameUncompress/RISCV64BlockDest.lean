import SnappyProofs.FrameUncompress.RISCV64RawSetup

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event site)

def blockDestTrace (p : Placement) : List Event :=
  [site p.code 302 4, site p.code 306 2,
    site p.code 308 2 [⟨.write, stackSlot p 12, 8⟩], site p.code 310 2 [⟨.write, stackSlot p 13, 8⟩]]

def blockDestMemory (p : Placement) (m : Memory) (produced size : Addr) : Memory :=
  (m.write64 (stackSlot p 12) (rawDestination p produced)).write64 (stackSlot p 13) size

structure BlockDest (start : Invocation) (before after : Cursor start) : Prop where
  pc : after.cpu.pc = start.place.code + 312#64
  destination : after.cpu.reg 5 = rawDestination start.place (before.cpu.reg 23)
  registers : ∀ r : Reg, r ≠ 5 → after.cpu.reg r = before.cpu.reg r
  memory : after.memory = blockDestMemory start.place before.memory (before.cpu.reg 23) (before.cpu.reg 7)

private theorem advanceReg (cpu : CPU) (width : Nat) (r : Reg) : (cpu.advance width).reg r = cpu.reg r := rfl

private theorem putOther (cpu : CPU) (r : Reg) (n : Addr) (apart : r ≠ 5) : (cpu.put 5 n).reg r = cpu.reg r := by
  rw [reg_put, ite_eq_right apart]
  split
  · rename_i zero
    subst r
    exact (reg_zero cpu).symm
  · rfl

theorem blockDest {start : Invocation} (entry : Entry start) (before : Cursor start)
    (pc : before.cpu.pc = start.place.code + 302#64) (sp : before.cpu.reg 2 = start.place.stack)
    (out : before.cpu.reg 20 = start.place.output) :
    ∃ after : Cursor start, Path start.place.code (blockDestTrace start.place) before.machine after.machine ∧
      BlockDest start before after := by
  let r0 : AtRow 302 4 (.ITYPE (24, .Regidx 20, .Regidx 5, .ADDI)) := ⟨rfl, rfl, rfl, rfl⟩
  let r1 : AtRow 306 2 (.C_ADD (.Regidx 5, .Regidx 23)) := ⟨rfl, rfl, rfl, rfl⟩
  let r2 : AtRow 308 2 (.C_SDSP (12, .Regidx 5)) := ⟨rfl, rfl, rfl, rfl⟩
  let r3 : AtRow 310 2 (.C_SDSP (13, .Regidx 7)) := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨a, e0, v0, m0⟩ := addImmediateRow entry before 5 20 24 r0 pc
  have apc : a.cpu.pc = start.place.code + 306#64 := advancedPC (offset := 302) (width := 4) pc (by rw [v0]; rfl)
  obtain ⟨b, e1, v1, m1⟩ := compressedAddRegisters entry a 5 23 r1 apc
  have bpc : b.cpu.pc = start.place.code + 308#64 := advancedPC (offset := 306) (width := 2) apc (by rw [v1]; rfl)
  have bSame (r : Reg) (apart : r ≠ 5) : b.cpu.reg r = before.cpu.reg r := by
    rw [v1, advanceReg, putOther _ _ _ apart, v0, advanceReg, putOther _ _ _ apart]
  have bDest : b.cpu.reg 5 = rawDestination start.place (before.cpu.reg 23) := by
    rw [v1]
    change a.cpu.reg 5 + a.cpu.reg 23 = _
    rw [v0]
    simp only [advanceReg, putOther _ _ _ (by decide : (23 : Reg) ≠ 5), out]
    rfl
  have bSP := (bSame 2 (by decide)).trans sp
  obtain ⟨c, e2, v2, m2⟩ := saveStackRow entry b 12 5 r2 bpc (by decide) bSP
  have cpc : c.cpu.pc = start.place.code + 310#64 := advancedPC (offset := 308) (width := 2) bpc (by rw [v2]; rfl)
  have cSP : c.cpu.reg 2 = start.place.stack := by rw [v2]; exact bSP
  obtain ⟨d, e3, v3, m3⟩ := saveStackRow entry c 13 7 r3 cpc (by decide) cSP
  refine ⟨d, Path.step e0 (Path.step e1 (Path.step e2 (Path.step e3 (.done _)))),
    ⟨advancedPC (offset := 310) (width := 2) cpc (by rw [v3]; rfl), ?_, ?_, ?_⟩⟩
  · rw [v3, advanceReg, v2, advanceReg, bDest]
  · exact fun r diff => by rw [v3, advanceReg, v2, advanceReg, bSame r diff]
  · rw [m3, m2, m1, m0, v2, advanceReg, bSame 7 (by decide), bDest]
    rfl

end Snappy.FrameUncompress.RISCV64
