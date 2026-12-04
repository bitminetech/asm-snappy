import SnappyProofs.FrameUncompress.RISCV64CrcSetup

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event site)

def crcChecked (p : Placement) (memory : Memory) : Prop :=
  memory.read64 (stackSlot p 10) = memory.read64 (stackSlot p 14)

instance (p : Placement) (m : Memory) : Decidable (crcChecked p m) := by unfold crcChecked; infer_instance

def crcCompareTrace (p : Placement) (matchResult : Bool) : List Event :=
  [site p.code 330 2 [⟨.read, stackSlot p 10, 8⟩],
   site p.code 332 2 [⟨.read, stackSlot p 14, 8⟩], site p.code 334 4] ++
    if matchResult then [site p.code 338 2 [⟨.read, stackSlot p 13, 8⟩], site p.code 340 2, site p.code 342 2] else []

private theorem keptWrite (s : CPU) (r dst : Reg) (x : Addr) (width : Nat) (apart : r ≠ dst) :
    ((s.put dst x).advance width).reg r = s.reg r := by
  change (s.put dst x).reg r = _
  rw [reg_put, ite_eq_right apart]
  split
  · rename_i zero
    subst r
    exact (reg_zero s).symm
  · rfl

set_option maxRecDepth 4096 in
theorem crcCompareReplay {start : Invocation} (entry : Entry start) (before : Cursor start)
    (pc : before.cpu.pc = start.place.code + 330#64) (sp : before.cpu.reg 2 = start.place.stack) :
    let ok := crcChecked start.place before.memory
    ∃ after : Cursor start, Path start.place.code (crcCompareTrace start.place (decide ok)) before.machine after.machine ∧
      after.cpu.pc = start.place.code + BitVec.ofNat 64 (if ok then 422 else 466) ∧
      after.cpu.reg 23 = (if ok then before.cpu.reg 23 + before.memory.read64 (stackSlot start.place 13)
        else before.cpu.reg 23) ∧
      (∀ r : Reg, r ≠ 5 → r ≠ 6 → r ≠ 23 → after.cpu.reg r = before.cpu.reg r) ∧ after.memory = before.memory := by
  let r0 : AtRow 330 2 (.C_LDSP (10, .Regidx 5)) := ⟨rfl, rfl, rfl, rfl⟩
  let r1 : AtRow 332 2 (.C_LDSP (14, .Regidx 6)) := ⟨rfl, rfl, rfl, rfl⟩
  let r2 : AtRow 334 4 (.BTYPE (132, .Regidx 6, .Regidx 5, .BNE)) := ⟨rfl, rfl, rfl, rfl⟩
  let r3 : AtRow 338 2 (.C_LDSP (13, .Regidx 5)) := ⟨rfl, rfl, rfl, rfl⟩
  let r4 : AtRow 340 2 (.C_ADD (.Regidx 23, .Regidx 5)) := ⟨rfl, rfl, rfl, rfl⟩
  let r5 : AtRow 342 2 (.C_J 40) := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨a, e0, v0, m0⟩ := loadStackRow entry before 10 5 r0 pc sp
  have apc : a.cpu.pc = start.place.code + 332#64 := advancedPC (offset := 330) (width := 2) pc (by rw [v0]; rfl)
  have aSP : a.cpu.reg 2 = start.place.stack := by rw [v0, keptWrite _ _ _ _ _ (by decide), sp]
  obtain ⟨b, e1, v1, m1⟩ := loadStackRow entry a 14 6 r1 apc aSP
  have bpc : b.cpu.pc = start.place.code + 334#64 := advancedPC (offset := 332) (width := 2) apc (by rw [v1]; rfl)
  have content : b.cpu.reg 5 = before.memory.read64 (stackSlot start.place 10) := by
    rw [v1, keptWrite _ _ _ _ _ (by decide), v0]
    rfl
  have expected : b.cpu.reg 6 = before.memory.read64 (stackSlot start.place 14) := by
    rw [v1, m0]
    rfl
  have test : branchTaken .BNE (b.cpu.reg 5) (b.cpu.reg 6) = !decide (crcChecked start.place before.memory) := by
    change (!(b.cpu.reg 5 == b.cpu.reg 6)) = _
    rw [content, expected]
    apply congrArg Bool.not
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq]
    rfl
  obtain ⟨c, e2, v2, m2⟩ := branchRow entry b 5 6 132 .BNE r2 bpc (target := 466) (by decide +kernel) (by decide)
  have cpc := congrArg CPU.pc v2
  change c.cpu.pc = start.place.code + BitVec.ofNat 64 (if branchTaken .BNE (b.cpu.reg 5) (b.cpu.reg 6)
    then 466 else 338) at cpc
  rw [test] at cpc
  have cKeeps (r : Reg) (h5 : r ≠ 5) (h6 : r ≠ 6) : c.cpu.reg r = before.cpu.reg r := by
    rw [v2]
    change b.cpu.reg r = _
    rw [v1, keptWrite _ _ _ _ _ h6, v0, keptWrite _ _ _ _ _ h5]
  have cMemory := m2.trans (m1.trans m0)
  dsimp only
  by_cases equal : crcChecked start.place before.memory
  · have ready : c.cpu.pc = start.place.code + 338#64 := by simpa [equal] using cpc
    have cSP := (cKeeps 2 (by decide) (by decide)).trans sp
    obtain ⟨d, e3, v3, m3⟩ := loadStackRow entry c 13 5 r3 ready cSP
    have dpc : d.cpu.pc = start.place.code + 340#64 := advancedPC (offset := 338) (width := 2) ready (by rw [v3]; rfl)
    obtain ⟨e, e4, v4, m4⟩ := compressedAddRegisters entry d 23 5 r4 dpc
    have epc : e.cpu.pc = start.place.code + 342#64 := advancedPC (offset := 340) (width := 2) dpc (by rw [v4]; rfl)
    obtain ⟨after, e5, v5, m5⟩ := jumpRow entry e 40 r5 epc (target := 422) (by decide +kernel) (by decide)
    refine ⟨after, ?_, ?_, ?_, ?_, m5.trans (m4.trans (m3.trans cMemory))⟩
    · rw [crcCompareTrace, decide_eq_true equal]
      exact Path.step e0 (Path.step e1 (Path.step e2 (Path.step e3 (Path.step e4 (Path.step e5 (.done _))))))
    · rw [v5, ite_eq_left equal]
    · rw [v5, ite_eq_left equal]
      change e.cpu.reg 23 = _
      rw [v4]
      change d.cpu.reg 23 + d.cpu.reg 5 = _
      have size : d.cpu.reg 5 = before.memory.read64 (stackSlot start.place 13) := by rw [v3, cMemory]; rfl
      rw [size, v3, keptWrite _ _ _ _ _ (by decide), cKeeps 23 (by decide) (by decide)]
    · intro r h5 h6 h23
      rw [v5]
      change e.cpu.reg r = _
      rw [v4, keptWrite _ _ _ _ _ h23, v3, keptWrite _ _ _ _ _ h5, cKeeps r h5 h6]
  · refine ⟨c, ?_, ?_, ?_, fun r h5 h6 _ => cKeeps r h5 h6, cMemory⟩
    · rw [crcCompareTrace, decide_eq_false equal]
      exact Path.step e0 (Path.step e1 (Path.step e2 (.done _)))
    · simpa [equal] using cpc
    · rw [ite_eq_right equal, cKeeps 23 (by decide) (by decide)]

end Snappy.FrameUncompress.RISCV64
