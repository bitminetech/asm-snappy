import SnappyProofs.FrameUncompress.RISCV64ReaderRun
import SnappyProofs.FrameUncompress.RISCV64LocalControl

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event site)

def readerGuardTrace (p : Placement) (error tooLarge : Bool) : List Event :=
  [site p.code 268 2] ++
  if error then [] else
    [site p.code 270 2 [⟨.read, stackSlot p 12, 8⟩], site p.code 272 2 [⟨.read, stackSlot p 13, 8⟩],
     site p.code 274 2, site p.code 276 4] ++
    if tooLarge then [] else [site p.code 280 4, site p.code 284 4]

private theorem regAdvance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl

private theorem putOther (s : CPU) (r d : Reg) (n : Addr) (h : r ≠ d) :
    (s.put d n).reg r = s.reg r := by
  rw [reg_put, ite_eq_right h]
  split
  · rename_i zero
    subst r
    exact (reg_zero s).symm
  · rfl

structure ReaderGuardResult (start : Invocation) (before after : Cursor start) (status : Addr) : Prop where
  pc : after.cpu.pc = start.place.code + BitVec.ofNat 64
    (if status ≠ 0#64 then 446 else if 65536 < (before.memory.read64 (stackSlot start.place 12)).toNat then 462
      else if (before.cpu.reg 19 - before.cpu.reg 23).toNat < (before.memory.read64 (stackSlot start.place 12)).toNat
        then 474 else 288)
  readWords : status = 0#64 →
    after.cpu.reg 7 = before.memory.read64 (stackSlot start.place 12) ∧
    after.cpu.reg 28 = before.memory.read64 (stackSlot start.place 13)
  registers : ∀ r : Reg, r ≠ 5 → r ≠ 7 → r ≠ 28 → after.cpu.reg r = before.cpu.reg r
  memory : after.memory = before.memory

set_option maxRecDepth 4096 in
theorem readerGuard {start : Invocation} (entry : Entry start) (before : Cursor start)
    (pc : before.cpu.pc = start.place.code + 268#64) (sp : before.cpu.reg 2 = start.place.stack) :
    ∃ after : Cursor start, Path start.place.code
      (readerGuardTrace start.place (decide (before.cpu.reg 10 ≠ 0#64))
        (decide (65536 < (before.memory.read64 (stackSlot start.place 12)).toNat))) before.machine after.machine ∧
      ReaderGuardResult start before after (before.cpu.reg 10) := by
  let r0 : AtRow 268 2 (.C_BNEZ (89, .Cregidx 2)) := ⟨rfl, rfl, rfl, rfl⟩
  let r1 : AtRow 270 2 (.C_LDSP (12, .Regidx 7)) := ⟨rfl, rfl, rfl, rfl⟩
  let r2 : AtRow 272 2 (.C_LDSP (13, .Regidx 28)) := ⟨rfl, rfl, rfl, rfl⟩
  let r3 : AtRow 274 2 (.C_LUI (16, .Regidx 5)) := ⟨rfl, rfl, rfl, rfl⟩
  let r4 : AtRow 276 4 (.BTYPE (186, .Regidx 7, .Regidx 5, .BLTU)) := ⟨rfl, rfl, rfl, rfl⟩
  let r5 : AtRow 280 4 (.RTYPE (.Regidx 23, .Regidx 19, .Regidx 5, .SUB)) := ⟨rfl, rfl, rfl, rfl⟩
  let r6 : AtRow 284 4 (.BTYPE (190, .Regidx 7, .Regidx 5, .BLTU)) := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨a, t0, v0, m0⟩ := statusBranch entry before 89 r0 pc (target := 446) (by decide +kernel) (by decide) rfl
  have aRegs (r : Reg) : a.cpu.reg r = before.cpu.reg r := by rw [v0]; rfl
  have aPC := congrArg CPU.pc v0
  change a.cpu.pc = start.place.code + BitVec.ofNat 64 (if before.cpu.reg 10#5 = 0#64 then 270 else 446) at aPC
  have inverse : before.cpu.reg 10#5 = 0#64 ↔ before.cpu.reg 10 = 0#64 := Iff.rfl
  by_cases ok : before.cpu.reg 10 = 0#64
  · have apc : a.cpu.pc = start.place.code + 270#64 := by
      rw [ite_eq_left (inverse.mpr ok)] at aPC
      exact aPC
    have aSP := (aRegs 2).trans sp
    obtain ⟨b, t1, v1, m1⟩ := loadStackRow entry a 12 7 r1 apc aSP
    have bpc : b.cpu.pc = start.place.code + 272#64 := advancedPC (offset := 270) (width := 2) apc (by rw [v1]; rfl)
    have bSP : b.cpu.reg 2 = start.place.stack := by rw [v1, regAdvance, putOther _ _ _ _ (by decide), aSP]
    obtain ⟨c, t2, v2, m2⟩ := loadStackRow entry b 13 28 r2 bpc bSP
    have cpc : c.cpu.pc = start.place.code + 274#64 := advancedPC (offset := 272) (width := 2) bpc (by rw [v2]; rfl)
    obtain ⟨d, t3, v3, m3⟩ := limitRow entry c r3 cpc
    have dpc : d.cpu.pc = start.place.code + 276#64 := advancedPC (offset := 274) (width := 2) cpc (by rw [v3]; rfl)
    have dCount : d.cpu.reg 7 = before.memory.read64 (stackSlot start.place 12) := by
      rw [v3, regAdvance, putOther _ _ _ _ (by decide), v2, regAdvance, putOther _ _ _ _ (by decide), v1, m0]
      rfl
    have dLength : d.cpu.reg 28 = before.memory.read64 (stackSlot start.place 13) := by
      rw [v3, regAdvance, putOther _ _ _ _ (by decide), v2, m1, m0]
      rfl
    have dLimit : d.cpu.reg 5 = 65536#64 := by rw [v3]; rfl
    have dRegs (r : Reg) (h5 : r ≠ 5) (h7 : r ≠ 7) (h28 : r ≠ 28) :
        d.cpu.reg r = before.cpu.reg r := by
      rw [v3, regAdvance, putOther _ _ _ _ h5, v2, regAdvance, putOther _ _ _ _ h28,
        v1, regAdvance, putOther _ _ _ _ h7, aRegs]
    have lim : branchTaken .BLTU (d.cpu.reg 5) (d.cpu.reg 7) =
        decide (65536 < (before.memory.read64 (stackSlot start.place 12)).toNat) := by
      rw [branchTaken, dLimit, dCount]
      rfl
    obtain ⟨e, t4, v4, m4⟩ := branchRow entry d 5 7 186 .BLTU r4 dpc (target := 462) (by decide +kernel) (by decide)
    have ePC := congrArg CPU.pc v4
    change e.cpu.pc = start.place.code + BitVec.ofNat 64 (if branchTaken .BLTU (d.cpu.reg 5) (d.cpu.reg 7)
      then 462 else 280) at ePC
    rw [lim] at ePC
    have eMem := m4.trans (m3.trans (m2.trans (m1.trans m0)))
    have eReg (r : Reg) : e.cpu.reg r = d.cpu.reg r := by rw [v4]; rfl
    by_cases large : 65536 < (before.memory.read64 (stackSlot start.place 12)).toNat
    · refine ⟨e, ?_, ⟨?_, fun _ => ⟨(eReg 7).trans dCount, (eReg 28).trans dLength⟩,
        fun r h5 h7 h28 => (eReg r).trans (dRegs r h5 h7 h28), eMem⟩⟩
      · rw [readerGuardTrace, decide_eq_false (fun bad => bad ok), decide_eq_true large]
        exact Path.step t0 (Path.step t1 (Path.step t2 (Path.step t3 (Path.step t4 (.done _)))))
      · simpa [ok, inverse.mpr ok, large] using ePC
    · have epc : e.cpu.pc = start.place.code + 280#64 := by simpa [large] using ePC
      obtain ⟨f, t5, v5, m5⟩ := subRow entry e 5 19 23 r5 epc
      have fpc : f.cpu.pc = start.place.code + 284#64 := advancedPC (offset := 280) (width := 4) epc (by rw [v5]; rfl)
      have fKept (r : Reg) (h5 : r ≠ 5) : f.cpu.reg r = d.cpu.reg r := by
        rw [v5, regAdvance, putOther _ _ _ _ h5, eReg]
      have quota : f.cpu.reg 5 = before.cpu.reg 19 - before.cpu.reg 23 := by
        rw [v5]
        change e.cpu.reg 19 - e.cpu.reg 23 = _
        rw [eReg, eReg, dRegs 19 (by decide) (by decide) (by decide), dRegs 23 (by decide) (by decide) (by decide)]
      have test : branchTaken .BLTU (f.cpu.reg 5) (f.cpu.reg 7) =
          decide ((before.cpu.reg 19 - before.cpu.reg 23).toNat < (before.memory.read64 (stackSlot start.place 12)).toNat) := by
        rw [branchTaken, quota, fKept 7 (by decide), dCount]
      obtain ⟨g, t6, v6, m6⟩ := branchRow entry f 5 7 190 .BLTU r6 fpc (target := 474) (by decide +kernel) (by decide)
      have gPC := congrArg CPU.pc v6
      change g.cpu.pc = start.place.code + BitVec.ofNat 64 (if branchTaken .BLTU (f.cpu.reg 5) (f.cpu.reg 7)
        then 474 else 288) at gPC
      rw [test] at gPC
      have gRegs (r : Reg) : g.cpu.reg r = f.cpu.reg r := by rw [v6]; rfl
      refine ⟨g, ?_, ⟨?_, fun _ => ⟨(gRegs 7).trans ((fKept 7 (by decide)).trans dCount),
        (gRegs 28).trans ((fKept 28 (by decide)).trans dLength)⟩,
        fun r h5 h7 h28 => (gRegs r).trans ((fKept r h5).trans (dRegs r h5 h7 h28)),
        m6.trans (m5.trans eMem)⟩⟩
      · rw [readerGuardTrace, decide_eq_false (fun bad => bad ok), decide_eq_false large]
        exact Path.step t0 (Path.step t1 (Path.step t2 (Path.step t3 (Path.step t4 (Path.step t5 (Path.step t6 (.done _)))))))
      · by_cases h : (before.cpu.reg 19 - before.cpu.reg 23).toNat < (before.memory.read64 (stackSlot start.place 12)).toNat
        <;> simpa [ok, inverse.mpr ok, large, h] using gPC
  · refine ⟨a, ?_, ⟨?_, fun success => False.elim (ok success), fun r _ _ _ => aRegs r, m0⟩⟩
    · rw [readerGuardTrace, decide_eq_true ok]
      exact Path.step t0 (.done _)
    · rw [ite_eq_left ok]
      rw [ite_eq_right (fun yes => ok (inverse.mp yes))] at aPC
      exact aPC

end Snappy.FrameUncompress.RISCV64
