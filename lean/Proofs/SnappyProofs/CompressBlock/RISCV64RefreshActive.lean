import SnappyProofs.CompressBlock.RISCV64RefreshWindow
import SnappyProofs.CompressBlock.RISCV64RefreshLookup

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event containsOffset pcEven_offset)
open Snappy.UncompressBlock.RISCV64 (Covers OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 19000000

private def equalRefresh : Site := ⟨754, .base 0xebcf81e3, .BTYPE (-350, .Regidx 28, .Regidx 31, .BEQ)⟩
private theorem equalRow : siteAt equalRefresh.offset = some equalRefresh := rfl

@[simp] private theorem reg_changePC (s : CPU) (pc : Addr) (r : Reg) :
    ({s with pc} : CPU).reg r = s.reg r := rfl

def activeIndex (start : Call) (level ending : Nat) : Nat :=
  (hashValue (wordAt start ending) level).toNat

def refreshActiveTrace (start : Call) (level ending candidate : Nat) : List Event :=
  refreshHashTrace start .active ending ++ (refreshSlotTrace start (activeIndex start level ending) ++
    (windowTrace start.code .refreshCandidate (start.source + BitVec.ofNat 64 candidate) ++
      [Snappy.ReadLength.RISCV64.site start.code 754 4]))

def ActiveKeeps (r : Reg) : Prop := r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 15 ∧ r ≠ 28 ∧ r ≠ 31

structure ActiveRefreshed (start : Call) (before after : Cursor start) (level ending candidate : Nat) : Prop where
  ran : Path image start.code (refreshActiveTrace start level ending candidate) before.machine after.machine
  pc : after.cpu.pc = start.code + (if wordAt start ending = wordAt start candidate then 404#64 else 758#64)
  prior : candidate < ending
  candidateValue : candidate = (before.memory.read16 (tableSlot start (activeIndex start level ending))).toNat
  candidateRegister : after.cpu.reg 15 = BitVec.ofNat 64 candidate
  kept : ∀ r, ActiveKeeps r → after.cpu.reg r = before.cpu.reg r
  table : ValidTable start after.memory level (ending + 1)
  memory : after.memory = writeByteList before.memory
    (storeBytes (n := 2) (tableSlot start (activeIndex start level ending)) (BitVec.ofNat 16 ending))
  outside : ∀ address, ¬start.scratchRegion.contains address 1 →
    after.memory.cells address = before.memory.cells address
  owns : ∀ past, (∀ i < 2 * tableCapacity level, Covers past (start.scratch + BitVec.ofNat 64 i)) →
    OwnsEvents (fun a => Borrowed start a 1) past (refreshActiveTrace start level ending candidate)

/-- Replace the active position's slot, compare its previous
candidate, and either begin an adjacent match or select a later probe. -/
theorem refreshMatchEnd {start : Call} (entry : Entry image start) (a : Cursor start)
    (level ending : Nat) (valid : level ≤ 6) (fits : ending + 4 ≤ start.input.length)
    (pc : a.cpu.pc = start.code + 658#64) (position : a.cpu.reg 25 = BitVec.ofNat 64 ending)
    (fixed : SearchFixed start a level) (table : ValidTable start a.memory level ending) :
    ∃ after : Cursor start, ∃ candidate, ActiveRefreshed start a after level ending candidate := by
  obtain ⟨b, hashed⟩ := refreshWindow entry a .active ending level valid fits pc fixed.source position fixed.multiplier fixed.shift
  have indexBound : activeIndex start level ending < tableCapacity level := hashFits _ valid
  have selected : b.cpu.reg 7 = BitVec.ofNat 64 (activeIndex start level ending) := by
    change b.cpu.reg RefreshHash.active.slot.output = _
    rw [hashed.hash]
    simp [activeIndex]
  have bTable := (hashed.keeps 19 (by decide) (by decide) (by decide) (by decide)).trans fixed.table
  obtain ⟨c, lookup, cPC, cand, cKeep, cMem⟩ := refreshSlot entry b valid indexBound hashed.pc selected bTable
  let candidate := (a.memory.read16 (tableSlot start (activeIndex start level ending))).toNat
  have earlier : candidate < ending := table _ indexBound
  have cCandidate : c.cpu.reg 15 = BitVec.ofNat 64 candidate := by
    rw [cand, hashed.memory]
    dsimp [candidate]
    simp
  have cSource := (cKeep 9 (by decide) (by decide)).trans
    ((hashed.keeps 9 (by decide) (by decide) (by decide) (by decide)).trans fixed.source)
  have address : c.cpu.reg 9 + c.cpu.reg Window.refreshCandidate.index = start.source + BitVec.ofNat 64 candidate := by
    change c.cpu.reg 9 + c.cpu.reg 15 = _
    rw [cSource, cCandidate]
  have readable : start.inputRegion.contains (start.source + BitVec.ofNat 64 candidate) 4 :=
    containsOffset (entry.regions start.inputRegion (by simp)) (by change candidate + 4 ≤ start.input.length; omega) (by decide)
  obtain ⟨d, loaded, dPC, dWord, dKeep, dMem⟩ :=
    loadWindowTrace entry c .refreshCandidate cPC (address.symm ▸ readable)
  rw [address] at loaded
  have target : d.cpu.pc + (-350 : BitVec 13).signExtend 64 = start.code + 404#64 := by
    rw [dPC]
    change start.code + 754#64 + (-350#64) = _
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (d.cpu.pc + (-350 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [target]
    have even : start.code.toNat % 2 = 0 := by have h := entry.codeAlign; omega
    exact pcEven_offset even (by decide)
  obtain ⟨after, branch, finalCPU, finalMem⟩ := d.branch entry equalRow dPC 31 28 (-350) .BEQ ⟨rfl, rfl⟩ aligned
  have e3 : observed d.cpu equalRefresh = Snappy.ReadLength.RISCV64.site start.code 754 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [dPC]
    rfl
  have matchesCurrent : d.cpu.reg 31 = (wordAt start ending).zeroExtend 64 :=
    (dKeep 31 (by decide) (by decide) (by decide)).trans
      ((cKeep 31 (by decide) (by decide)).trans (hashed.word (by decide)))
  have priorWord : d.cpu.reg 28 = (wordAt start candidate).zeroExtend 64 := by
    change d.cpu.reg Window.refreshCandidate.result = _
    rw [dWord, address, windowSource entry c (by omega)]
  have kept (r : Reg) : after.cpu.reg r = d.cpu.reg r :=
    (congrArg (fun s : CPU => s.reg r) finalCPU).trans (reg_changePC _ _ _)
  have memory : after.memory = writeByteList a.memory
      (storeBytes (n := 2) (tableSlot start (activeIndex start level ending)) (BitVec.ofNat 16 ending)) := by
    have bPos := (hashed.keeps 25 (by decide) (by decide) (by decide) (by decide)).trans position
    rw [finalMem, dMem, cMem, hashed.memory, bPos]
    rw [BitVec.setWidth_ofNat_of_le (by decide : 16 ≤ 64)]
  have span := entry.count
  have cap := (tableCapacity_bounds valid).2
  refine ⟨after, candidate, ⟨Path.append hashed.ran (Path.append lookup (Path.append loaded
    (.next (e3 ▸ branch) (.done _)))), ?_, earlier, rfl, ?_, ?_, ?_, memory, ?_, ?_⟩⟩
  · have fall : (d.cpu.advance 4).pc = start.code + 758#64 := by
      rw [CPU.advance, dPC, BitVec.add_assoc]
      rfl
    have equal : (wordAt start ending).zeroExtend 64 = (wordAt start candidate).zeroExtend 64 ↔
        wordAt start ending = wordAt start candidate := by
      constructor
      · intro same
        have low := congrArg (fun w : Addr => w.setWidth 32) same
        simpa using low
      · intro same
        rw [same]
    rw [finalCPU, branchTaken, matchesCurrent, priorWord, target, fall]
    by_cases same : wordAt start ending = wordAt start candidate
    · rw [beq_iff_eq.mpr (equal.mpr same)]
      simp [same]
    · rw [beq_eq_false_iff_ne.mpr (fun wide => same (equal.mp wide))]
      simp [same]
  · exact (kept 15).trans ((dKeep 15 (by decide) (by decide) (by decide)).trans cCandidate)
  · intro r untouched
    obtain ⟨p5, p6, p7, p15, p28, p31⟩ := untouched
    exact (kept r).trans ((dKeep r p5 p6 p28).trans ((cKeep r p7 p15).trans (hashed.keeps r p5 p6 p31 p7)))
  · rw [memory]
    exact table_store_valid valid table indexBound (by omega) (by omega)
  · intro a outside
    rw [memory]
    exact table_store_frame entry _ (by omega) _ _ outside
  · intro past covered
    apply OwnsEvents.append (hashed.owns past)
    apply OwnsEvents.append (ownsRefreshSlot level _ indexBound _ (fun i hi => (covered i hi).extend))
    apply OwnsEvents.append (ownsWindow entry _ _ readable _)
    exact ownsInstructions start.code [(754, 4)] _ _

end Snappy.CompressBlock.RISCV64
