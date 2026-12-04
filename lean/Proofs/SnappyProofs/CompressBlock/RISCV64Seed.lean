import SnappyProofs.CompressBlock.RISCV64LoadWindow
import SnappyProofs.CompressBlock.RISCV64Hash

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event containsOffset)

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private def multiplierHigh : Site := ⟨82, .base 0x1e35adb7, .UTYPE (0x1e35a, .Regidx 27, .LUI)⟩
private def multiplierLow : Site := ⟨86, .base 0x7bdd8d93, .ITYPE (0x7bd, .Regidx 27, .Regidx 27, .ADDI)⟩
private def searchLimit : Site := ⟨90, .base 0xff190b93, .ITYPE (-15, .Regidx 18, .Regidx 23, .ADDI)⟩
private def firstLiteral : Site := ⟨94, .compressed 0x4c01, .C_LI (0, .Regidx 24)⟩
private def firstProbe : Site := ⟨96, .compressed 0x4c85, .C_LI (1, .Regidx 25)⟩

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl

def SeedUntouched (r : Reg) : Prop :=
  r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 23 ∧ r ≠ 24 ∧ r ≠ 25 ∧ r ≠ 26 ∧ r ≠ 27

private def seedRows : List (Nat × Nat) := [(82, 4), (86, 4), (90, 4), (94, 2), (96, 2)]
private def seedPrelude (code : Addr) : List Event :=
  seedRows.map (fun (offset, width) => Snappy.ReadLength.RISCV64.site code offset width)

def seedTrace (start : Call) : List Event :=
  seedPrelude start.code ++ (windowTrace start.code .first (start.source + 1#64) ++
    hashTrace start.code .initial)

theorem ownsSeed {start : Call} (entry : Entry image start) (large : 17 ≤ start.input.length)
    (past : List Event) : Snappy.UncompressBlock.RISCV64.OwnsEvents
      (fun a => Borrowed start a 1) past (seedTrace start) := by
  have readable : start.inputRegion.contains (start.source + 1#64) 4 :=
    containsOffset (offset := 1) (entry.regions start.inputRegion (by simp))
      (by change 1 + 4 ≤ start.input.length; omega) (by decide)
  unfold seedTrace
  apply Snappy.UncompressBlock.RISCV64.OwnsEvents.append
  · exact ownsInstructions start.code seedRows _ _
  · apply Snappy.UncompressBlock.RISCV64.OwnsEvents.append
    · exact ownsWindow entry _ _ readable _
    · exact ownsInstructions start.code [(136, 4), (140, 4)] _ _

structure SearchSeed (start : Call) (before after : Cursor start) (trace : List Event) (level : Nat) : Prop where
  executed : Path image start.code trace before.machine after.machine
  steps : trace.length = 18
  pc : after.cpu.pc = start.code + 144#64
  guard : after.cpu.reg 23 = BitVec.ofNat 64 (start.input.length - 15)
  pending : after.cpu.reg 24 = 0#64
  position : after.cpu.reg 25 = 1#64
  multiplier : after.cpu.reg 27 = 0x1e35a7bd#64
  hash : after.cpu.reg 26 = (hashValue ((windowValue before.memory (start.source + 1#64)).setWidth 32) level).zeroExtend 64
  unchanged : ∀ r, SeedUntouched r → after.cpu.reg r = before.cpu.reg r
  memory : after.memory = before.memory

theorem seedSearch {start : Call} (entry : Entry image start) (c : Cursor start) (level : Nat)
    (bound : level ≤ 6) (large : 17 ≤ start.input.length) (pc : c.cpu.pc = start.code + 82#64)
    (source : c.cpu.reg 9 = start.source) (length : c.cpu.reg 18 = BitVec.ofNat 64 start.input.length)
    (distance : c.cpu.reg 22 = BitVec.ofNat 64 (tableShift level)) :
    ∃ after : Cursor start, SearchSeed start c after (seedTrace start) level := by
  have high : RegisterRetires c.machine 4 multiplierHigh.instruction
      ((c.cpu.put 27 0x1e35a000#64).advance 4) := by
    apply retire_register_write _ _ c.registers
    change (execute_UTYPE 0x1e35a (.Regidx 27) .LUI).run (setNextPC c.machine (c.cpu.advance 4).pc) = _
    simp [execute_UTYPE, run_map, run_writeGpr, sign_extend, Sail.BitVec.signExtend, RETIRE_SUCCESS]
  obtain ⟨a, p0, aCPU, aMem⟩ := c.regStep entry (site := multiplierHigh) rfl pc high
  have aPC : a.cpu.pc = start.code + 86#64 := by simp only [aCPU, CPU.advance, pc_put, pc, BitVec.add_assoc]; rfl
  have low : RegisterRetires a.machine 4 multiplierLow.instruction
      ((a.cpu.put 27 (a.cpu.reg 27 + (0x7bd : BitVec 12).signExtend 64)).advance 4) := by
    apply retire_register_write _ _ a.registers
    exact run_ITYPE _ _ (a.registers.next (a.cpu.advance 4).pc) 27 27 0x7bd .ADDI
  obtain ⟨b, p1, bCPU, bMem⟩ := a.regStep entry (site := multiplierLow) rfl aPC low
  have bPC : b.cpu.pc = start.code + 90#64 := by simp only [bCPU, CPU.advance, pc_put, aPC, BitVec.add_assoc]; rfl
  have maximum : RegisterRetires b.machine 4 searchLimit.instruction
      ((b.cpu.put 23 (b.cpu.reg 18 + (-15 : BitVec 12).signExtend 64)).advance 4) := by
    apply retire_register_write _ _ b.registers
    exact run_ITYPE _ _ (b.registers.next (b.cpu.advance 4).pc) 23 18 (-15) .ADDI
  obtain ⟨d, p2, dCPU, dMem⟩ := b.regStep entry (site := searchLimit) rfl bPC maximum
  have dPC : d.cpu.pc = start.code + 94#64 := by simp only [dCPU, CPU.advance, pc_put, bPC, BitVec.add_assoc]; rfl
  obtain ⟨e, p3, eCPU, eMem⟩ := d.regStep entry (site := firstLiteral) rfl dPC (retire_C_LI _ _ d.registers 24 0)
  have ePC : e.cpu.pc = start.code + 96#64 := by simp only [eCPU, CPU.advance, pc_put, dPC, BitVec.add_assoc]; rfl
  obtain ⟨f, p4, fCPU, fMem⟩ := e.regStep entry (site := firstProbe) rfl ePC (retire_C_LI _ _ e.registers 25 1)
  have fPC : f.cpu.pc = start.code + BitVec.ofNat 64 Window.first.offset := by
    simp only [fCPU, CPU.advance, pc_put, ePC, BitVec.add_assoc]
    rfl
  have fSource : f.cpu.reg 9 = start.source := by
    simpa [fCPU, eCPU, dCPU, bCPU, aCPU, reg_put] using source
  have fPosition : f.cpu.reg 25 = 1#64 := by simp [fCPU, reg_put]
  have address : f.cpu.reg 9 + f.cpu.reg Window.first.index = start.source + 1#64 := by
    change f.cpu.reg 9 + f.cpu.reg 25 = _
    rw [fSource, fPosition]
  have readable : start.inputRegion.contains (f.cpu.reg 9 + f.cpu.reg Window.first.index) 4 := by
    rw [address]
    exact containsOffset (offset := 1) (entry.regions start.inputRegion (by simp))
      (by change 1 + 4 ≤ start.input.length; omega) (by decide)
  obtain ⟨g, read, gPC, word, gKeep, gMem⟩ := loadWindowTrace entry f .first fPC readable
  rw [address] at read
  have readyHash : g.cpu.pc = start.code + BitVec.ofNat 64 HashSlot.initial.offset := gPC
  have fMultiplier : f.cpu.reg 27 = 0x1e35a7bd#64 := by simp [fCPU, eCPU, dCPU, bCPU, aCPU, reg_put]
  have gMultiplier : g.cpu.reg 27 = 0x1e35a7bd#64 := (gKeep 27 (by decide) (by decide) (by decide)).trans fMultiplier
  have fDistance : f.cpu.reg 22 = BitVec.ofNat 64 (tableShift level) := by
    simpa [fCPU, eCPU, dCPU, bCPU, aCPU, reg_put] using distance
  have gDistance : g.cpu.reg 22 = BitVec.ofNat 64 (tableShift level) :=
    (gKeep 22 (by decide) (by decide) (by decide)).trans fDistance
  obtain ⟨after, hashed, finalPC, hashedWord, hKeep, hMem⟩ :=
    hashPairTrace entry g .initial level bound readyHash gMultiplier gDistance
  have rest := Path.append read hashed
  have e0 : observed c.cpu multiplierHigh = Snappy.ReadLength.RISCV64.site start.code 82 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc]
    rfl
  have e1 : observed a.cpu multiplierLow = Snappy.ReadLength.RISCV64.site start.code 86 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [aPC]
    rfl
  have e2 : observed b.cpu searchLimit = Snappy.ReadLength.RISCV64.site start.code 90 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [bPC]
    rfl
  have e3 : observed d.cpu firstLiteral = Snappy.ReadLength.RISCV64.site start.code 94 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [dPC]
    rfl
  have e4 : observed e.cpu firstProbe = Snappy.ReadLength.RISCV64.site start.code 96 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [ePC]
    rfl
  have ran : Path image start.code (seedTrace start) c.machine after.machine := by
    change Path image start.code
      (Snappy.ReadLength.RISCV64.site start.code 82 4 ::
       Snappy.ReadLength.RISCV64.site start.code 86 4 ::
       Snappy.ReadLength.RISCV64.site start.code 90 4 ::
       Snappy.ReadLength.RISCV64.site start.code 94 2 ::
       Snappy.ReadLength.RISCV64.site start.code 96 2 ::
       (windowTrace start.code .first (start.source + 1#64) ++ hashTrace start.code .initial)) _ _
    exact .next (e0 ▸ p0) (.next (e1 ▸ p1) (.next (e2 ▸ p2) (.next (e3 ▸ p3) (.next (e4 ▸ p4) rest))))
  refine ⟨after, ⟨ran,
    rfl, finalPC, ?_, ?_, ?_, ?_, ?_, ?_, hMem.trans (gMem.trans (fMem.trans (eMem.trans (dMem.trans (bMem.trans aMem)))))⟩⟩
  · have oldCount : c.cpu.reg 18#5 = BitVec.ofNat 64 start.input.length := length
    have observed : after.cpu.reg 23 = BitVec.ofNat 64 start.input.length + (-15#64) := by
      rw [hKeep 23 (by decide), gKeep 23 (by decide) (by decide) (by decide)]
      simp [fCPU, eCPU, dCPU, bCPU, aCPU, oldCount, reg_put]
    rw [observed]
    have addNat : start.input.length - 15 + 15 = start.input.length := by omega
    have add : BitVec.ofNat 64 start.input.length = BitVec.ofNat 64 (start.input.length - 15) + 15#64 := by
      change _ = BitVec.ofNat 64 (start.input.length - 15) + BitVec.ofNat 64 15
      rw [BitVec.ofNat_add_ofNat, addNat]
    rw [add]
    rw [BitVec.add_assoc, show (15#64 : Addr) + (-15#64) = 0#64 by decide, BitVec.add_zero]
  · rw [hKeep 24 (by decide), gKeep 24 (by decide) (by decide) (by decide)]
    simp [fCPU, eCPU, reg_put]
  · exact ((hKeep 25 (by decide)).trans (gKeep 25 (by decide) (by decide) (by decide))).trans fPosition
  · exact (hKeep 27 (by decide)).trans gMultiplier
  · change after.cpu.reg 26 = (hashValue ((g.cpu.reg 7).setWidth 32) level).zeroExtend 64 at hashedWord
    rw [hashedWord]
    change g.cpu.reg 7 = _ at word
    rw [word, address, fMem, eMem, dMem, bMem, aMem]
  · intro r kept
    obtain ⟨p5, p6, p7, p23, p24, p25, p26, p27⟩ := kept
    rw [hKeep r p26, gKeep r p5 p6 p7]
    by_cases zero : r = (0 : Reg)
    · subst r; rw [reg_zero, reg_zero]
    · simp only [fCPU, eCPU, dCPU, bCPU, aCPU, reg_advance, reg_put, ite_eq_right zero,
        ite_eq_right p23, ite_eq_right p24, ite_eq_right p25, ite_eq_right p27]

theorem seedTrace_public {left right : Call} (shared : PublicEq left right) :
    seedTrace left = seedTrace right := by
  simp only [seedTrace, shared.code, shared.source]

end Snappy.CompressBlock.RISCV64
