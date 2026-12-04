import SnappyProofs.FrameUncompress.RISCV64StackRows
import SnappyProofs.FrameUncompress.RISCV64CallControl

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event site)
open Snappy.GetUncompressedLength.RISCV64 (stackArgImmediate)

def readerSetupTrace (p : Placement) : List Event :=
  [site p.code 256 2 [⟨.write, stackSlot p 10, 8⟩],
   site p.code 258 2 [⟨.write, stackSlot p 11, 8⟩], site p.code 260 2, site p.code 262 2, site p.code 264 4]

def readerSetupMemory (p : Placement) (m : Memory) (payload size : Addr) : Memory :=
  (m.write64 (stackSlot p 10) payload).write64 (stackSlot p 11) size

structure ReaderSetup (start : Invocation) (before after : Cursor start) : Prop where
  pc : after.cpu.pc = readerBase start.place.code
  ra : after.cpu.reg 1 = start.place.code + 268#64
  input : after.cpu.reg 10 = stackSlot start.place 10
  output : after.cpu.reg 11 = stackSlot start.place 12
  registers : ∀ r : Reg, r ≠ 1 → r ≠ 10 → r ≠ 11 → after.cpu.reg r = before.cpu.reg r
  memory : after.memory = readerSetupMemory start.place before.memory (before.cpu.reg 7) (before.cpu.reg 30)

private theorem regArg (cpu : CPU) (dst r : Reg) (offset : Addr) (apart : r ≠ dst) :
    ((cpu.put dst (cpu.reg 2 + offset)).advance 2).reg r = cpu.reg r := by
  change (cpu.put dst _).reg r = _
  rw [reg_put, ite_eq_right apart]
  split
  · rename_i zero
    subst r
    exact (reg_zero cpu).symm
  · rfl

set_option maxRecDepth 4096 in
theorem readerSetupReplay {start : Invocation} (entry : Entry start) (before : Cursor start)
    (pc : before.cpu.pc = start.place.code + 256#64) (sp : before.cpu.reg 2 = start.place.stack) :
    ∃ after : Cursor start, Path start.place.code (readerSetupTrace start.place) before.machine after.machine ∧
      ReaderSetup start before after := by
  let r0 : AtRow 256 2 (.C_SDSP (10, .Regidx 7)) := ⟨rfl, rfl, rfl, rfl⟩
  let r1 : AtRow 258 2 (.C_SDSP (11, .Regidx 30)) := ⟨rfl, rfl, rfl, rfl⟩
  let r2 : AtRow 260 2 (.C_ADDI4SPN (.Cregidx 2, 20)) := ⟨rfl, rfl, rfl, rfl⟩
  let r3 : AtRow 262 2 (.C_ADDI4SPN (.Cregidx 3, 24)) := ⟨rfl, rfl, rfl, rfl⟩
  let r4 : AtRow 264 4 (.JAL (-2840, .Regidx 1)) := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨a, e0, v0, m0⟩ := saveStackRow entry before 10 7 r0 pc (by decide) sp
  have apc : a.cpu.pc = start.place.code + 258#64 := advancedPC (offset := 256) (width := 2) pc (by rw [v0]; rfl)
  have aSP : a.cpu.reg 2 = start.place.stack := by rw [v0]; exact sp
  obtain ⟨b, e1, v1, m1⟩ := saveStackRow entry a 11 30 r1 apc (by decide) aSP
  have bpc : b.cpu.pc = start.place.code + 260#64 := advancedPC (offset := 258) (width := 2) apc (by rw [v1]; rfl)
  obtain ⟨c, e2, v2, m2⟩ := stackArgRow entry b 2 10 20 r2 bpc rfl
  have cpc : c.cpu.pc = start.place.code + 262#64 := advancedPC (offset := 260) (width := 2) bpc (by rw [v2]; rfl)
  obtain ⟨d, e3, v3, m3⟩ := stackArgRow entry c 3 11 24 r3 cpc rfl
  have dpc : d.cpu.pc = start.place.code + 264#64 := advancedPC (offset := 262) (width := 2) cpc (by rw [v3]; rfl)
  have lands : d.cpu.pc + (-2840#21).signExtend 64 = readerBase start.place.code := by
    have delta : (264#64) + (-2840#21).signExtend 64 = -2576#64 := by decide +kernel
    rw [dpc, BitVec.add_assoc, delta, readerBase]
    bv_omega
  have aligned : Sail.BitVec.access (readerBase start.place.code) 0 = 0#1 := by
    have route : readerBase start.place.code = start.place.code + BitVec.ofNat 64 (2^64 - 2576) := by
      change start.place.code - 2576#64 = start.place.code + (-2576#64)
      bv_omega
    rw [route]
    exact offsetEven entry (by decide)
  obtain ⟨after, e4, v4, m4⟩ := jalRow entry d (-2840) r4 dpc (readerBase start.place.code) lands aligned
  have bKeeps (r : Reg) : b.cpu.reg r = before.cpu.reg r := by rw [v1, v0]; rfl
  refine ⟨after, Path.step e0 (Path.step e1 (Path.step e2 (Path.step e3 (Path.step e4 (.done _))))),
    ⟨congrArg CPU.pc v4, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [v4]
    rfl
  · rw [v4]
    change (d.cpu.put 1 (start.place.code + 268#64)).reg 10 = _
    rw [reg_put]
    change d.cpu.reg 10 = _
    rw [v3, regArg _ _ _ _ (by decide), v2]
    change b.cpu.reg 2 + 80#64 = _
    rw [bKeeps, sp]
    rfl
  · rw [v4]
    change (d.cpu.put 1 (start.place.code + 268#64)).reg 11 = _
    rw [reg_put]
    change d.cpu.reg 11 = _
    rw [v3]
    change c.cpu.reg 2 + 96#64 = _
    rw [v2, regArg _ _ _ _ (by decide), bKeeps, sp]
    rfl
  · intro r h1 h10 h11
    rw [v4]
    change (d.cpu.put 1 (start.place.code + 268#64)).reg r = _
    rw [reg_put, ite_eq_right h1]
    split
    · rename_i zero
      subst r
      exact (reg_zero before.cpu).symm
    · rw [v3, regArg _ _ _ _ h11, v2, regArg _ _ _ _ h10, bKeeps]
  · rw [m4, m3, m2, m1, m0, v0]
    rfl

end Snappy.FrameUncompress.RISCV64
