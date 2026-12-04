import SnappyProofs.FrameUncompress.RISCV64ReaderSetup
import SnappyProofs.FrameUncompress.RISCV64JumpRows

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event site)

def crcSetupTrace (p : Placement) : List Event :=
  [site p.code 322 2, site p.code 324 2, site p.code 326 4]

structure CrcSetup (start : Invocation) (before after : Cursor start) : Prop where
  pc : after.cpu.pc = crcBase start.place.code
  ra : after.cpu.reg 1 = start.place.code + 330#64
  descriptor : after.cpu.reg 10 = stackSlot start.place 12
  output : after.cpu.reg 11 = stackSlot start.place 10
  registers : ∀ r : Reg, r ≠ 1 → r ≠ 10 → r ≠ 11 → after.cpu.reg r = before.cpu.reg r
  memory : after.memory = before.memory

private theorem regArg (cpu : CPU) (dst r : Reg) (offset : Addr) (apart : r ≠ dst) :
    ((cpu.put dst (cpu.reg 2 + offset)).advance 2).reg r = cpu.reg r := by
  change (cpu.put dst _).reg r = _
  rw [reg_put, ite_eq_right apart]
  split
  · rename_i zero
    subst r
    exact (reg_zero cpu).symm
  · rfl

theorem crcSetupReplay {start : Invocation} (entry : Entry start) (before : Cursor start)
    (pc : before.cpu.pc = start.place.code + 322#64) (sp : before.cpu.reg 2 = start.place.stack) :
    ∃ after : Cursor start, Path start.place.code (crcSetupTrace start.place) before.machine after.machine ∧
      CrcSetup start before after := by
  let r0 : AtRow 322 2 (.C_ADDI4SPN (.Cregidx 2, 24)) := ⟨rfl, rfl, rfl, rfl⟩
  let r1 : AtRow 324 2 (.C_ADDI4SPN (.Cregidx 3, 20)) := ⟨rfl, rfl, rfl, rfl⟩
  let r2 : AtRow 326 4 (.JAL (-2518, .Regidx 1)) := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨a, e0, v0, m0⟩ := stackArgRow entry before 2 10 24 r0 pc rfl
  have apc : a.cpu.pc = start.place.code + 324#64 := advancedPC (offset := 322) (width := 2) pc (by rw [v0]; rfl)
  obtain ⟨b, e1, v1, m1⟩ := stackArgRow entry a 3 11 20 r1 apc rfl
  have bpc : b.cpu.pc = start.place.code + 326#64 := advancedPC (offset := 324) (width := 2) apc (by rw [v1]; rfl)
  have lands : b.cpu.pc + (-2518#21).signExtend 64 = crcBase start.place.code := by
    have delta : (326#64) + (-2518#21).signExtend 64 = -2192#64 := by decide +kernel
    rw [bpc, BitVec.add_assoc, delta, crcBase]
    bv_omega
  have aligned : Sail.BitVec.access (crcBase start.place.code) 0 = 0#1 := by
    have route : crcBase start.place.code = start.place.code + BitVec.ofNat 64 (2^64 - 2192) := by
      change start.place.code - 2192#64 = start.place.code + (-2192#64)
      bv_omega
    rw [route]
    exact offsetEven entry (by decide)
  obtain ⟨after, e2, v2, m2⟩ := jalRow entry b (-2518) r2 bpc (crcBase start.place.code) lands aligned
  refine ⟨after, Path.step e0 (Path.step e1 (Path.step e2 (.done _))),
    ⟨congrArg CPU.pc v2, ?_, ?_, ?_, ?_, m2.trans (m1.trans m0)⟩⟩
  · rw [v2]
    rfl
  · rw [v2]
    change (b.cpu.put 1 (start.place.code + 330#64)).reg 10 = _
    rw [reg_put]
    change b.cpu.reg 10 = _
    rw [v1, regArg _ _ _ _ (by decide), v0]
    change before.cpu.reg 2 + 96#64 = _
    rw [sp]
    rfl
  · rw [v2]
    change (b.cpu.put 1 (start.place.code + 330#64)).reg 11 = _
    rw [reg_put]
    change b.cpu.reg 11 = _
    rw [v1]
    change a.cpu.reg 2 + 80#64 = _
    rw [v0, regArg _ _ _ _ (by decide), sp]
    rfl
  · intro r h1 h10 h11
    rw [v2]
    change (b.cpu.put 1 (start.place.code + 330#64)).reg r = _
    rw [reg_put, ite_eq_right h1]
    split
    · rename_i zero
      subst r
      exact (reg_zero before.cpu).symm
    · rw [v1, regArg _ _ _ _ h11, v0, regArg _ _ _ _ h10]

end Snappy.FrameUncompress.RISCV64
