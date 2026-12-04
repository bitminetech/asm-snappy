import SnappyProofs.FrameUncompress.RISCV64BlockSetup
import SnappyProofs.FrameUncompress.RISCV64Scope
import SnappyProofs.FrameUncompress.RISCV64LocalControl

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event site)

def blockSourceTrace (p : Placement) : List Event :=
  [site p.code 288 2 [⟨.read, stackSlot p 10, 8⟩], site p.code 290 2,
   site p.code 292 2 [⟨.write, stackSlot p 10, 8⟩],
   site p.code 294 2 [⟨.read, stackSlot p 11, 8⟩], site p.code 296 4,
   site p.code 300 2 [⟨.write, stackSlot p 11, 8⟩]]

def blockSourceMemory (p : Placement) (m : Memory) (skip : Addr) : Memory :=
  let payload := m.read64 (stackSlot p 10)
  let count := m.read64 (stackSlot p 11)
  (m.write64 (stackSlot p 10) (payload + skip)).write64 (stackSlot p 11) (count - skip)

structure BlockSource (start : Invocation) (before after : Cursor start) : Prop where
  pc : after.cpu.pc = start.place.code + 302#64
  registers : ∀ r : Reg, r ≠ 5 → after.cpu.reg r = before.cpu.reg r
  memory : after.memory = blockSourceMemory start.place before.memory (before.cpu.reg 28)

private theorem regAdvance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl

private theorem putOther (s : CPU) (r : Reg) (value : Addr) (h : r ≠ 5) :
    (s.put 5 value).reg r = s.reg r := by
  rw [reg_put, ite_eq_right h]
  split
  · rename_i zero
    subst r
    exact (reg_zero s).symm
  · rfl

set_option maxRecDepth 4096 in
theorem blockSourceReplay {start : Invocation} (entry : Entry start) (before : Cursor start)
    (pc : before.cpu.pc = start.place.code + 288#64) (sp : before.cpu.reg 2 = start.place.stack) :
    ∃ after : Cursor start, Path start.place.code (blockSourceTrace start.place) before.machine after.machine ∧
      BlockSource start before after := by
  let r0 : AtRow 288 2 (.C_LDSP (10, .Regidx 5)) := ⟨rfl, rfl, rfl, rfl⟩
  let r1 : AtRow 290 2 (.C_ADD (.Regidx 5, .Regidx 28)) := ⟨rfl, rfl, rfl, rfl⟩
  let r2 : AtRow 292 2 (.C_SDSP (10, .Regidx 5)) := ⟨rfl, rfl, rfl, rfl⟩
  let r3 : AtRow 294 2 (.C_LDSP (11, .Regidx 5)) := ⟨rfl, rfl, rfl, rfl⟩
  let r4 : AtRow 296 4 (.RTYPE (.Regidx 28, .Regidx 5, .Regidx 5, .SUB)) := ⟨rfl, rfl, rfl, rfl⟩
  let r5 : AtRow 300 2 (.C_SDSP (11, .Regidx 5)) := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨a, e0, v0, m0⟩ := loadStackRow entry before 10 5 r0 pc sp
  have apc : a.cpu.pc = start.place.code + 290#64 := advancedPC (offset := 288) (width := 2) pc (by rw [v0]; rfl)
  obtain ⟨b, e1, v1, m1⟩ := compressedAddRegisters entry a 5 28 r1 apc
  have bpc : b.cpu.pc = start.place.code + 292#64 := advancedPC (offset := 290) (width := 2) apc (by rw [v1]; rfl)
  have bKeeps (r : Reg) (diff : r ≠ 5) : b.cpu.reg r = before.cpu.reg r := by
    rw [v1, regAdvance, putOther _ _ _ diff, v0, regAdvance, putOther _ _ _ diff]
  have bSP := (bKeeps 2 (by decide)).trans sp
  obtain ⟨c, e2, v2, m2⟩ := saveStackRow entry b 10 5 r2 bpc (by decide) bSP
  have cpc : c.cpu.pc = start.place.code + 294#64 := advancedPC (offset := 292) (width := 2) bpc (by rw [v2]; rfl)
  have cSP : c.cpu.reg 2 = start.place.stack := by rw [v2]; exact bSP
  obtain ⟨d, e3, v3, m3⟩ := loadStackRow entry c 11 5 r3 cpc cSP
  have dpc : d.cpu.pc = start.place.code + 296#64 := advancedPC (offset := 294) (width := 2) cpc (by rw [v3]; rfl)
  obtain ⟨e, e4, v4, m4⟩ := subRow entry d 5 5 28 r4 dpc
  have epc : e.cpu.pc = start.place.code + 300#64 := advancedPC (offset := 296) (width := 4) dpc (by rw [v4]; rfl)
  have dKeeps (r : Reg) (diff : r ≠ 5) : d.cpu.reg r = before.cpu.reg r := by
    rw [v3, regAdvance, putOther _ _ _ diff, v2, regAdvance, bKeeps r diff]
  have eKeeps (r : Reg) (diff : r ≠ 5) : e.cpu.reg r = before.cpu.reg r := by
    rw [v4, regAdvance, putOther _ _ _ diff, dKeeps r diff]
  have eSP := (eKeeps 2 (by decide)).trans sp
  obtain ⟨after, e5, v5, m5⟩ := saveStackRow entry e 11 5 r5 epc (by decide) eSP
  have bValue : b.cpu.reg 5 = before.memory.read64 (stackSlot start.place 10) + before.cpu.reg 28 := by
    rw [v1]
    change a.cpu.reg 5 + a.cpu.reg 28 = _
    have value : a.cpu.reg 5 = before.memory.read64 (stackSlot start.place 10) := by rw [v0]; rfl
    rw [value, v0, regAdvance, putOther _ _ _ (by decide)]
  have cWord : c.memory.read64 (stackSlot start.place 11) = before.memory.read64 (stackSlot start.place 11) := by
    rw [m2, m1, m0, slotPairWord, ite_eq_right (by decide : (11 : Fin 16) ≠ 10)]
  have eValue : e.cpu.reg 5 = before.memory.read64 (stackSlot start.place 11) - before.cpu.reg 28 := by
    rw [v4]
    change d.cpu.reg 5 - d.cpu.reg 28 = _
    have value : d.cpu.reg 5 = before.memory.read64 (stackSlot start.place 11) := by rw [v3, cWord]; rfl
    rw [value, dKeeps 28 (by decide)]
  refine ⟨after, Path.step e0 (Path.step e1 (Path.step e2 (Path.step e3 (Path.step e4 (Path.step e5 (.done _)))))),
    ⟨advancedPC (offset := 300) (width := 2) epc (by rw [v5]; rfl), ?_, ?_⟩⟩
  · intro r diff
    rw [v5, regAdvance, eKeeps r diff]
  · rw [m5, m4, m3, m2, m1, m0, bValue, eValue]
    rfl

end Snappy.FrameUncompress.RISCV64
