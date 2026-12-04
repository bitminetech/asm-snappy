import SnappyProofs.FrameUncompress.RISCV64Envelope

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event site)

private theorem dispatchRows :
    AtRow 144 4 (.ITYPE (255, .Regidx 0, .Regidx 5, .ADDI)) ∧
    AtRow 148 4 (.BTYPE (196, .Regidx 5, .Regidx 28, .BEQ)) ∧
    AtRow 152 2 (.C_LI (1, .Regidx 5)) ∧
    AtRow 154 4 (.BTYPE (268, .Regidx 28, .Regidx 5, .BLTU)) ∧
    AtRow 158 2 (.C_LI (4, .Regidx 5)) ∧
    AtRow 160 4 (.BTYPE (302, .Regidx 5, .Regidx 24, .BLTU)) := by
  repeat' apply And.intro
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩

def dispatchEvents (p : Placement) (tag : UInt8) : List Event :=
  [site p.code 144 4, site p.code 148 4] ++
    if tag.toNat = 255 then [] else [site p.code 152 2, site p.code 154 4] ++
      if 1 < tag.toNat then [] else [site p.code 158 2, site p.code 160 4]

def dispatchPC (p : Placement) (tag : UInt8) (size : Nat) : Addr :=
  p.code + (if tag.toNat = 255 then 344#64 else if 1 < tag.toNat then 422#64 else if size < 4 then 462#64 else 164#64)

private theorem advanceReg (s : CPU) (width : Nat) (r : Reg) : (s.advance width).reg r = s.reg r := rfl

private theorem retained {before after : CPU} {value : Addr} {width : Nat}
    (updated : after = (before.put 5 value).advance width) (r : Reg) (different : r ≠ 5) :
    after.reg r = before.reg r := by
  by_cases zero : r = 0
  · rw [zero, reg_zero, reg_zero]
  · rw [updated, advanceReg, reg_put, ite_eq_right zero, ite_eq_right different]

set_option maxHeartbeats 15000000 in
theorem dispatch_chunk {start : Invocation} (entry : Entry start) (before : Cursor start)
    {tag : UInt8} {size : Nat} (pc : before.cpu.pc = start.place.code + 144#64)
    (type : before.cpu.reg 28 = laneWord tag) (length : (before.cpu.reg 24).toNat = size) :
    ∃ after : Cursor start, Path start.place.code (dispatchEvents start.place tag) before.machine after.machine ∧
      after.cpu.pc = dispatchPC start.place tag size ∧ after.memory = before.memory ∧
      ∀ r : Reg, r ≠ 5 → after.cpu.reg r = before.cpu.reg r := by
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := dispatchRows
  obtain ⟨a, p0, aView, aMem⟩ := addImmediateRow entry before 5 0 255 r0 pc
  have apc : a.cpu.pc = start.place.code + 148#64 := advancedPC pc (congrArg CPU.pc aView)
  have identifierWord : a.cpu.reg 5 = 255#64 := by
    rw [aView, advanceReg, reg_put]
    simp only [BitVec.reduceEq, ↓reduceIte, reg_zero]
    rfl
  have matchTag : branchTaken .BEQ (a.cpu.reg 28) (a.cpu.reg 5) = decide (tag.toNat = 255) := by
    change (a.cpu.reg 28 == a.cpu.reg 5) = _
    rw [identifierWord, retained aView 28 (by decide), type]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    change laneWord tag = 255#64 ↔ _
    constructor
    · intro equal
      rw [← laneWordNat tag, equal]
      rfl
    · intro equal
      apply BitVec.eq_of_toNat_eq
      rw [laneWordNat, equal]
      rfl
  obtain ⟨b, p1, bView, bMem⟩ := branchRow entry a 28 5 196 .BEQ r1 apc
    (target := 344) (by decide +kernel) (by decide)
  have bpc := congrArg CPU.pc bView
  change b.cpu.pc = start.place.code + BitVec.ofNat 64 (if branchTaken .BEQ (a.cpu.reg 28) (a.cpu.reg 5)
    then 344 else 152) at bpc
  rw [matchTag] at bpc
  have bReg (r : Reg) (diff : r ≠ 5) : b.cpu.reg r = before.cpu.reg r :=
    (show b.cpu.reg r = a.cpu.reg r by rw [bView]; rfl).trans (retained aView r diff)
  have first := Path.step p0 (Path.step p1 (.done _))
  by_cases identifier : tag.toNat = 255
  · exact ⟨b, by simpa [dispatchEvents, identifier] using first,
      by simpa [dispatchPC, identifier] using bpc, bMem.trans aMem, bReg⟩
  · have ready : b.cpu.pc = start.place.code + 152#64 := by simpa [identifier] using bpc
    obtain ⟨c, p2, cView, cMem⟩ := liRow entry b 5 1 r2 ready
    have cpc : c.cpu.pc = start.place.code + 154#64 := advancedPC ready (congrArg CPU.pc cView)
    have threshold : c.cpu.reg 5 = 1#64 := by rw [cView]; rfl
    have cReg (r : Reg) (diff : r ≠ 5) : c.cpu.reg r = before.cpu.reg r :=
      (retained cView r diff).trans (bReg r diff)
    have skippable : branchTaken .BLTU (c.cpu.reg 5) (c.cpu.reg 28) = decide (1 < tag.toNat) := by
      rw [branchTaken, threshold, cReg 28 (by decide), type, laneWordNat]
      rfl
    obtain ⟨d, p3, dView, dMem⟩ := branchRow entry c 5 28 268 .BLTU r3 cpc
      (target := 422) (by decide +kernel) (by decide)
    have dpc := congrArg CPU.pc dView
    change d.cpu.pc = start.place.code + BitVec.ofNat 64 (if branchTaken .BLTU (c.cpu.reg 5) (c.cpu.reg 28)
      then 422 else 158) at dpc
    rw [skippable] at dpc
    have dReg (r : Reg) (diff : r ≠ 5) : d.cpu.reg r = before.cpu.reg r :=
      (show d.cpu.reg r = c.cpu.reg r by rw [dView]; rfl).trans (cReg r diff)
    have frontPath := first.append (Path.step p2 (Path.step p3 (.done _)))
    by_cases shouldSkip : 1 < tag.toNat
    · refine ⟨d, ?_, ?_, dMem.trans (cMem.trans (bMem.trans aMem)), dReg⟩
      · simpa [dispatchEvents, identifier, shouldSkip] using frontPath
      · simpa [dispatchPC, identifier, shouldSkip] using dpc
    · have next : d.cpu.pc = start.place.code + 158#64 := by simpa [shouldSkip] using dpc
      obtain ⟨e, p4, eView, eMem⟩ := liRow entry d 5 4 r4 next
      have epc : e.cpu.pc = start.place.code + 160#64 := advancedPC next (congrArg CPU.pc eView)
      have eReg (r : Reg) (diff : r ≠ 5) : e.cpu.reg r = before.cpu.reg r :=
        (retained eView r diff).trans (dReg r diff)
      have minimum : e.cpu.reg 5 = 4#64 := by rw [eView]; rfl
      have short : branchTaken .BLTU (e.cpu.reg 24) (e.cpu.reg 5) = decide (size < 4) := by
        rw [branchTaken, minimum, eReg 24 (by decide), length]
        rfl
      obtain ⟨f, p5, fView, fMem⟩ := branchRow entry e 24 5 302 .BLTU r5 epc
        (target := 462) (by decide +kernel) (by decide)
      have fpc := congrArg CPU.pc fView
      change f.cpu.pc = start.place.code + BitVec.ofNat 64 (if branchTaken .BLTU (e.cpu.reg 24) (e.cpu.reg 5)
        then 462 else 164) at fpc
      rw [short] at fpc
      refine ⟨f, ?_, ?_, fMem.trans (eMem.trans (dMem.trans (cMem.trans (bMem.trans aMem)))), ?_⟩
      · simpa [dispatchEvents, identifier, shouldSkip] using frontPath.append (Path.step p4 (Path.step p5 (.done _)))
      · by_cases small : size < 4 <;> simpa [dispatchPC, identifier, shouldSkip, small] using fpc
      · intro r diff
        exact (show f.cpu.reg r = e.cpu.reg r by rw [fView]; rfl).trans (eReg r diff)

end Snappy.FrameUncompress.RISCV64
