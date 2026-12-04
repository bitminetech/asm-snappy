import SnappyProofs.CompressBlock.RISCV64RefreshWindow
import SnappyProofs.CompressBlock.RISCV64RefreshPriorSlot

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.UncompressBlock.RISCV64 (OwnsEvents)

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def priorIndex (start : Call) (level ending : Nat) : Nat :=
  (hashValue (wordAt start (ending - 1)) level).toNat

def refreshPriorTrace (start : Call) (level ending : Nat) : List Event :=
  refreshIndexTrace start.code .prior ++ (refreshHashTrace start .prior (ending - 1) ++
    priorSlotTrace start (priorIndex start level ending))

def PriorKeeps (r : Reg) : Prop := r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17

structure PriorRefreshed (start : Call) (before after : Cursor start) (level ending : Nat) : Prop where
  ran : Path image start.code (refreshPriorTrace start level ending) before.machine after.machine
  pc : after.cpu.pc = start.code + 658#64
  kept : ∀ r, PriorKeeps r → after.cpu.reg r = before.cpu.reg r
  previous : after.cpu.reg 17 = BitVec.ofNat 64 (ending - 1)
  table : ValidTable start after.memory level ending
  memory : after.memory = writeByteList before.memory
    (storeBytes (n := 2) (tableSlot start (priorIndex start level ending)) (BitVec.ofNat 16 (ending - 1)))
  outside : ∀ address, ¬start.scratchRegion.contains address 1 →
    after.memory.cells address = before.memory.cells address
  owns : ∀ past, OwnsEvents (fun a => Borrowed start a 1) past (refreshPriorTrace start level ending)

/-- Refresh the slot for the preceding source position before the
compressor compares the active position against its next candidate. -/
theorem refreshPredecessor {start : Call} (entry : Entry image start) (a : Cursor start)
    (level previous ending : Nat) (valid : level ≤ 6) (positive : 0 < ending)
    (progress : previous < ending) (fits : ending + 4 ≤ start.input.length)
    (pc : a.cpu.pc = start.code + 600#64) (position : a.cpu.reg 25 = BitVec.ofNat 64 ending)
    (fixed : SearchFixed start a level) (table : ValidTable start a.memory level previous) :
    ∃ after : Cursor start, PriorRefreshed start a after level ending := by
  obtain ⟨b, p0, bPC, bIndex, bKeep, bMem⟩ := refreshIndex entry a .prior ending positive pc position
  obtain ⟨c, hashed⟩ := refreshWindow entry b .prior (ending - 1) level valid (by omega) bPC
    ((bKeep 9 (by decide)).trans fixed.source) bIndex
    ((bKeep 27 (by decide)).trans fixed.multiplier) ((bKeep 22 (by decide)).trans fixed.shift)
  have selected : c.cpu.reg 7 = BitVec.ofNat 64 (priorIndex start level ending) := by
    change c.cpu.reg RefreshHash.prior.slot.output = _
    rw [hashed.hash]
    simp [priorIndex]
  have keep (r : Reg) (pr : PriorKeeps r) : c.cpu.reg r = a.cpu.reg r := by
    obtain ⟨p5, p6, p7, p17⟩ := pr
    exact (hashed.keeps r p5 p6 p7 p7).trans (bKeep r p17)
  have indexFits : priorIndex start level ending < tableCapacity level := hashFits _ valid
  have scratch := (keep 19 (by unfold PriorKeeps; decide)).trans fixed.table
  obtain ⟨after, p2, finalPC, lastKeep, lastMemory⟩ := refreshPriorSlot entry c valid indexFits hashed.pc selected scratch
  have oldIndex : c.cpu.reg 17 = BitVec.ofNat 64 (ending - 1) :=
    (hashed.keeps 17 (by decide) (by decide) (by decide) (by decide)).trans bIndex
  have mem : after.memory = writeByteList a.memory
      (storeBytes (n := 2) (tableSlot start (priorIndex start level ending)) (BitVec.ofNat 16 (ending - 1))) := by
    rw [lastMemory, hashed.memory, bMem, oldIndex]
    congr 2
    exact BitVec.setWidth_ofNat_of_le (by decide) _
  have cap := (tableCapacity_bounds valid).2
  have inputCap := entry.count
  refine ⟨after, ⟨Path.append p0 (Path.append hashed.ran p2), finalPC,
    fun r h => (lastKeep r h.2.2.1).trans (keep r h), (lastKeep 17 (by decide)).trans oldIndex,
    ?_, mem, ?_, ?_⟩⟩
  · rw [mem]
    have invariant := table_store_valid valid table indexFits (by omega : previous ≤ ending - 1)
      (by omega : ending - 1 < 65536)
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ ending)] using invariant
  · intro address outside
    rw [mem]
    exact table_store_frame entry _ (by omega) _ _ outside
  · intro past
    exact (ownsInstructions start.code [(600, 4)] _ past).append
      ((hashed.owns _).append (ownsPriorSlot start _ _))

end Snappy.CompressBlock.RISCV64
