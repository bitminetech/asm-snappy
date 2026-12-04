import SnappyProofs.Crc32c.RISCV64Arithmetic
import SnappyProofs.Crc32c.RISCV64Control
import SnappyProofs.Crc32c.RISCV64Policy
import SnappyProofs.Crc32c.RISCV64Word
import SnappyProofs.Crc32c.RISCV64Trace

noncomputable section

namespace Snappy.Crc32c.RISCV64

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar
open SnappyProofs.Crc32c (linkedTableStep)

def byteValue (memory : Memory) (s : CPU) : UInt8 := UInt8.ofBitVec (memory.read8 (s.reg 12))

def indexFor (memory : Memory) (s : CPU) : Fin 256 :=
  let index := byteIndex ((s.reg 15).setWidth 32) (byteValue memory s)
  ⟨index.toNat, index.isLt⟩

private def selectPlan : List Arithmetic :=
  [.compressedImmediate 12 1, .xor 5 5 15, .andImmediate 5 5 255,
   .compressedLeft 5 2, .compressedAdd 5 14]

private def finishPlan : List Arithmetic := [.crcRightEight, .xor 15 15 5]

def selectedView (memory : Memory) (s : CPU) : CPU :=
  selectPlan.foldl Arithmetic.result (Load.byte.result memory s)

def updatedView (memory : Memory) (s : CPU) : CPU :=
  finishPlan.foldl Arithmetic.result (Load.table.result memory (selectedView memory s))

def bodyView (memory : Memory) (s : CPU) : CPU := jumpView (updatedView memory s)

def selectSites : List Site := (sites.drop 10).take 5
def updateSites : List Site := (sites.drop 16).take 2
def bodySites : List Site := (sites.drop 9).take 10

def bodyEvents (base cursor : Addr) (index : Fin 256) : List Event :=
  [siteEvent base (slot ⟨9, by decide⟩) [(cursor, 1)]] ++
    (selectSites.map (siteEvent base ·) ++
      ([siteEvent base (slot ⟨15, by decide⟩)
          [(base + BitVec.ofNat 64 tableOffset + BitVec.ofNat 64 (4 * index.val), 4)]] ++
        (updateSites.map (siteEvent base ·) ++ [siteEvent base (slot ⟨18, by decide⟩)])))

private theorem selected_pc (memory : Memory) (s : CPU) :
    (selectedView memory s).pc = s.pc + 18#64 := by
  simp [selectedView, selectPlan, Arithmetic.result, Load.result, Load.bytes, CPU.advance,
    CPU.put, BitVec.add_assoc]

private theorem updated_pc (memory : Memory) (s : CPU) :
    (updatedView memory s).pc = s.pc + 28#64 := by
  simp [updatedView, finishPlan, Arithmetic.result, Load.result, Load.bytes, CPU.advance, CPU.put,
    selected_pc, BitVec.add_assoc]

theorem body_pc {initial s : CPU} (memory : Memory) (pc : s.pc = initial.pc + 26#64) :
    (bodyView memory s).pc = initial.pc + 22#64 := by
  change (updatedView memory s).pc + (-32#64) = _
  rw [updated_pc, pc, BitVec.add_assoc, BitVec.add_assoc]
  rfl

private theorem selected_address (memory : Memory) (s initial : CPU)
    (table : s.reg 14 = tableStart initial) :
    (selectedView memory s).reg 5 = tableAddress initial (indexFor memory s) := by
  have mask := padded_index (s.reg 15) (byteValue memory s)
  change (((memory.read8 (s.reg 12)).setWidth 64 ^^^ s.reg 15) &&& 255#64) =
    (byteIndex ((s.reg 15).setWidth 32) (byteValue memory s)).setWidth 64 at mask
  have state : (selectedView memory s).reg 5 =
      ((((memory.read8 (s.reg 12)).setWidth 64 ^^^ s.reg 15) &&& 255#64) <<< 2) + s.reg 14 := by
    simp [selectedView, selectPlan, Load.result, Load.bytes, Load.address, Load.dst, Load.value,
      Arithmetic.result, CPU.put, CPU.advance, CPU.reg]
  rw [state, mask, table]
  let index := byteIndex ((s.reg 15).setWidth 32) (byteValue memory s)
  change (index.setWidth 64 <<< 2) + tableStart initial =
    tableStart initial + BitVec.ofNat 64 (4 * index.toNat)
  rw [BitVec.add_comm (index.setWidth 64 <<< 2) (tableStart initial)]
  calc
    tableStart initial + (index.setWidth 64 <<< 2) =
        initial.pc + BitVec.ofNat 64 (tableOffset + 4 * index.toNat) :=
      table_address initial.pc tableOffset index
    _ = _ := by rw [tableStart, BitVec.ofNat_add, BitVec.add_assoc]

theorem body_cursor (memory : Memory) (s : CPU) :
    (bodyView memory s).reg 12 = s.reg 12 + 1#64 := by
  simp [bodyView, updatedView, selectedView, selectPlan, finishPlan, jumpView, Load.result, Load.bytes,
    Load.dst, Arithmetic.result, CPU.put, CPU.advance, CPU.reg]

theorem body_keeps (memory : Memory) (s : CPU) (r : Reg)
    (five : r ≠ 5) (twelve : r ≠ 12) (fifteen : r ≠ 15) :
    (bodyView memory s).reg r = s.reg r := by
  change r ≠ 5#5 at five
  change r ≠ 12#5 at twelve
  change r ≠ 15#5 at fifteen
  simp [bodyView, updatedView, selectedView, selectPlan, finishPlan, jumpView, Load.result, Load.dst,
    Arithmetic.result, CPU.put, CPU.advance, CPU.reg, five, twelve, fifteen]

theorem body_crc (memory : Memory) (initial s : CPU)
    (table : s.reg 14 = tableStart initial)
    (image : ∀ index : Fin 256, memory.read32 (tableAddress initial index) =
      (SnappyModels.Crc32c.tableWords[index.val]!).toBitVec)
    (normalized : ((s.reg 15).setWidth 32).setWidth 64 = s.reg 15) :
    (bodyView memory s).reg 15 =
      (linkedTableStep ((s.reg 15).setWidth 32) (byteValue memory s)).setWidth 64 := by
  have state : (bodyView memory s).reg 15 = (s.reg 15 >>> 8) ^^^
      (memory.read32 ((selectedView memory s).reg 5)).setWidth 64 := by
    simp [bodyView, updatedView, finishPlan, Load.result, Load.bytes, Load.address, Load.dst, Load.value,
      Arithmetic.result, CPU.put, CPU.advance, CPU.reg, jumpView, selectedView, selectPlan]
  rw [state, selected_address memory s initial table, image]
  have result := crc_update ((s.reg 15).setWidth 32) (byteValue memory s)
  rw [normalized] at result
  exact result

set_option maxHeartbeats 4000000 in
theorem fetched_body {entry m : RegisterMachine} {initial s : CPU} {memory : Memory}
    (code : CallCode entry memory initial.pc) (profile : DecodeProfile entry) (bare : BareMachine entry)
    (policy : DataPolicy entry memory initial)
    (view : RegistersAgree m s) (held : SystemRegistersAgree entry m) (ram : RAMAgrees memory m)
    (pc : s.pc = initial.pc + 26#64) (table : s.reg 14 = tableStart initial)
    (offset : Nat) (fits : offset < (payloadCount memory initial).toNat)
    (cursor : s.reg 12 = payloadStart memory initial + BitVec.ofNat 64 offset) :
    ∃ after, FetchedRun initial.pc m bodySites after ∧ RegistersAgree after (bodyView memory s) ∧
      after.mem = m.mem ∧ SystemRegistersAgree m after ∧
      events initial.pc m bodySites = bodyEvents initial.pc (s.reg 12) (indexFor memory s) := by
  have byteGrant : LoadGrant (setNextPC m (s.advance 4).pc) memory (s.reg 12) 1 := by
    rw [cursor]
    exact policy.payload _ (seeded_keeps held (s.advance 4).pc) offset fits
  obtain ⟨byte, first, readView, readMem, readSys⟩ := fetch_load (s := s) code profile bare view held ram
    .byte (slot ⟨9, by decide⟩) (slot_mem _) pc rfl rfl byteGrant
  let start := Load.byte.result memory s
  have readPC : start.pc = initial.pc + 30#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  obtain ⟨indexed, selectExec, indexedView, indexedMem, indexedSys⟩ := fetch_arithmetic
    entry memory initial.pc code profile bare selectSites selectPlan 30
    (by exact ⟨rfl, rfl, rfl, rfl, rfl, True.intro⟩)
    (fun _ member => List.mem_of_mem_drop (List.mem_of_mem_take member)) rfl
    byte start readView (held.trans readSys) readPC (ram_after ram readMem)
  let atTable := selectedView memory s
  have atTablePC : atTable.pc = initial.pc + 44#64 := by
    change (selectedView memory s).pc = _
    rw [selected_pc, pc, BitVec.add_assoc]
    rfl
  have tableGrant : LoadGrant (setNextPC indexed (atTable.advance 4).pc) memory (atTable.reg 5) 4 := by
    change LoadGrant _ _ ((selectedView memory s).reg 5) 4
    rw [selected_address memory s initial table]
    exact policy.table _ (seeded_keeps (held.trans (readSys.trans indexedSys)) (atTable.advance 4).pc)
      (indexFor memory s)
  obtain ⟨read, tableExec, afterTable, tableMem, tableSys⟩ := fetch_load (s := atTable)
    code profile bare indexedView (held.trans (readSys.trans indexedSys))
    (ram_after ram (indexedMem.trans readMem)) .table (slot ⟨15, by decide⟩) (slot_mem _)
    atTablePC rfl rfl tableGrant
  have updatePC : (Load.table.result memory atTable).pc = initial.pc + 48#64 := by
    change atTable.pc + 4#64 = _
    rw [atTablePC, BitVec.add_assoc]
    rfl
  obtain ⟨updated, updatedExec, updateView, updateMem, updateSys⟩ := fetch_arithmetic
    entry memory initial.pc code profile bare updateSites finishPlan 48
    (by exact ⟨rfl, rfl, True.intro⟩)
    (fun _ member => List.mem_of_mem_drop (List.mem_of_mem_take member)) rfl
    read (Load.table.result memory atTable) afterTable (held.trans (readSys.trans (indexedSys.trans tableSys)))
    updatePC (ram_after ram (tableMem.trans (indexedMem.trans readMem)))
  have transferPC : (updatedView memory s).pc = initial.pc + 54#64 := by
    rw [updated_pc, pc, BitVec.add_assoc]
    rfl
  have target : Sail.BitVec.access (initial.pc + 22#64) 0 = 0#1 :=
    code.aligned (slot ⟨8, by decide⟩) (slot_mem _)
  obtain ⟨done, transfer, transferView, transferMem, transferSys⟩ :=
    fetch_jump (s := updatedView memory s) code profile bare updateView
      (held.trans (readSys.trans (indexedSys.trans (tableSys.trans updateSys))))
      (ram_after ram (updateMem.trans (tableMem.trans (indexedMem.trans readMem)))) transferPC target
  refine ⟨done, first.append (selectExec.append (tableExec.append (updatedExec.append transfer))),
    transferView, transferMem.trans (updateMem.trans (tableMem.trans (indexedMem.trans readMem))),
    readSys.trans (indexedSys.trans (tableSys.trans (updateSys.trans transferSys))), ?_⟩
  have layout : bodySites = [slot ⟨9, by decide⟩] ++
      (selectSites ++ ([slot ⟨15, by decide⟩] ++ (updateSites ++ [slot ⟨18, by decide⟩]))) := rfl
  have byteEvent : observed initial.pc m (slot ⟨9, by decide⟩) =
      siteEvent initial.pc (slot ⟨9, by decide⟩) [(s.reg 12, 1)] := by
    change siteEvent initial.pc (slot ⟨9, by decide⟩) [((readGpr m 12).getD 0, 1)] = _
    rw [view.gprs]
    rfl
  have tableEvent : observed initial.pc indexed (slot ⟨15, by decide⟩) =
      siteEvent initial.pc (slot ⟨15, by decide⟩) [(tableAddress initial (indexFor memory s), 4)] := by
    change siteEvent initial.pc (slot ⟨15, by decide⟩) [((readGpr indexed 5).getD 0, 4)] = _
    rw [indexedView.gprs]
    change siteEvent initial.pc (slot ⟨15, by decide⟩) [((selectedView memory s).reg 5, 4)] = _
    rw [selected_address memory s initial table]
  rw [layout, events_append first, events_append selectExec, events_append tableExec,
    events_append updatedExec, events_one first, events_one tableExec, byteEvent, tableEvent,
    events_registerOnly selectExec (registerOnly_all (by decide +kernel)),
    events_registerOnly updatedExec (registerOnly_all (by decide +kernel)),
    events_registerOnly transfer (registerOnly_all (by decide +kernel))]
  rfl

end Snappy.Crc32c.RISCV64
