import SnappyProofs.Crc32c.RISCV64Arithmetic
import SnappyProofs.Crc32c.RISCV64Policy
import SnappyProofs.Crc32c.RISCV64Trace

noncomputable section

namespace Snappy.Crc32c.RISCV64

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar

def setupALU : List Arithmetic :=
  [.compressedAdd 13 12, .upper 14 1 true, .immediate 14 14 0xa7e,
   .loadImmediate 16 63, .right 16 16 32, .move 15 16]

def setupReads (memory : Memory) (initial : CPU) : CPU :=
  Load.count.result memory (Load.start.result memory initial)

def loopEntry (memory : Memory) (initial : CPU) : CPU :=
  setupALU.foldl Arithmetic.result (setupReads memory initial)

def setupPath : List Site := sites.take 8

private def aluPath : List Site := (sites.drop 2).take 6

def setupEvents (s : CPU) : List Event :=
  [siteEvent s.pc (slot ⟨0, by decide⟩) [(s.reg 10, 8)],
    siteEvent s.pc (slot ⟨1, by decide⟩) [(s.reg 10 + 8#64, 8)]] ++
      aluPath.map (siteEvent s.pc ·)

theorem setup_pc (memory : Memory) (initial : CPU) :
    (loopEntry memory initial).pc = initial.pc + 22#64 := by
  simp [loopEntry, setupReads, setupALU, Load.result, Load.bytes, Arithmetic.result, CPU.put,
    CPU.advance, BitVec.add_assoc]

theorem setup_cursor (memory : Memory) (initial : CPU) :
    (loopEntry memory initial).reg 12 = payloadStart memory initial := by
  simp [loopEntry, setupReads, setupALU, Load.result, Load.value, Load.address, Load.bytes, Load.dst,
    Arithmetic.result, CPU.put, CPU.advance, CPU.reg, payloadStart]

theorem setup_limit (memory : Memory) (initial : CPU) :
    (loopEntry memory initial).reg 13 = payloadStart memory initial + payloadCount memory initial := by
  simp [loopEntry, setupReads, setupALU, Load.result, Load.value, Load.address, Load.bytes, Load.dst,
    Arithmetic.result, CPU.put, CPU.advance, CPU.reg, payloadStart, payloadCount, BitVec.add_comm]

theorem setup_table (memory : Memory) (initial : CPU) :
    (loopEntry memory initial).reg 14 = tableStart initial := by
  simp [loopEntry, setupReads, setupALU, Load.result, Load.bytes, Load.dst, Arithmetic.result,
    upperValue, CPU.put, CPU.advance, CPU.reg, tableStart, BitVec.add_assoc]
  rfl

theorem setup_crc (memory : Memory) (initial : CPU) :
    (loopEntry memory initial).reg 15 = 0xffffffff#64 ∧ (loopEntry memory initial).reg 16 = 0xffffffff#64 := by
  simp [loopEntry, setupReads, setupALU, Load.result, Load.dst, Load.bytes, Arithmetic.result,
    upperValue, CPU.put, CPU.advance, CPU.reg]

theorem setup_keeps (memory : Memory) (initial : CPU) (r : Reg)
    (a : r ≠ 12) (b : r ≠ 13) (c : r ≠ 14) (d : r ≠ 15) (e : r ≠ 16) :
    (loopEntry memory initial).reg r = initial.reg r := by
  change r ≠ 12#5 at a
  change r ≠ 13#5 at b
  change r ≠ 14#5 at c
  change r ≠ 15#5 at d
  change r ≠ 16#5 at e
  simp [loopEntry, setupReads, setupALU, Load.result, Load.dst, Arithmetic.result,
    CPU.put, CPU.advance, CPU.reg, a, b, c, d, e]

set_option maxHeartbeats 3000000 in
theorem fetched_setup (m : RegisterMachine) (s : CPU) (memory : Memory)
    (view : RegistersAgree m s) (ram : RAMAgrees memory m)
    (profile : DecodeProfile m) (bare : BareMachine m) (code : CallCode m memory s.pc)
    (policy : DataPolicy m memory s) :
    ∃ after, FetchedRun s.pc m setupPath after ∧ RegistersAgree after (loopEntry memory s) ∧
      after.mem = m.mem ∧ SystemRegistersAgree m after ∧ events s.pc m setupPath = setupEvents s := by
  have same : SystemRegistersAgree m m := fun _ _ => rfl
  have firstGrant := policy.start _ (seeded_keeps same (s.advance 2).pc)
  have initialPC : s.pc = s.pc + BitVec.ofNat 64 (slot ⟨0, by decide⟩).offset := by
    change s.pc = s.pc + 0#64
    rw [BitVec.add_zero]
  obtain ⟨first, startPath, projected, mem, sys⟩ := fetch_load (s := s) code profile bare view same ram
    .start (slot ⟨0, by decide⟩) (slot_mem _) initialPC rfl rfl firstGrant
  let loaded := Load.start.result memory s
  have countPC : loaded.pc = s.pc + 2#64 := rfl
  have countAddress : loaded.reg 10 = s.reg 10 := rfl
  have countGrant : LoadGrant (setNextPC first (loaded.advance 2).pc) memory
      (Load.count.address loaded) 8 := by
    change LoadGrant _ _ (loaded.reg 10 + 8#64) 8
    rw [countAddress]
    exact policy.count _ (seeded_keeps sys (loaded.advance 2).pc)
  obtain ⟨second, countPath, countView, secondMem, secondSys⟩ := fetch_load
    (s := loaded) code profile bare projected sys (ram_after ram mem) .count
    (slot ⟨1, by decide⟩) (slot_mem _) countPC rfl rfl countGrant
  have readyPC : (setupReads memory s).pc = s.pc + 4#64 := by
    change s.pc + 2#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨done, alu, finalView, finalMem, finalSys⟩ := fetch_arithmetic m memory s.pc code profile bare
    aluPath setupALU 4
    (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩)
    (fun _ member => List.mem_of_mem_drop (List.mem_of_mem_take member)) rfl
    second (setupReads memory s) countView (sys.trans secondSys) readyPC
    (ram_after ram (secondMem.trans mem))
  refine ⟨done, startPath.append (countPath.append alu), finalView,
    finalMem.trans (secondMem.trans mem), sys.trans (secondSys.trans finalSys), ?_⟩
  have prefixRows : setupPath = [slot ⟨0, by decide⟩] ++ [slot ⟨1, by decide⟩] ++ aluPath := rfl
  have firstEvent : observed s.pc m (slot ⟨0, by decide⟩) =
      siteEvent s.pc (slot ⟨0, by decide⟩) [(s.reg 10, 8)] := by
    change siteEvent s.pc (slot ⟨0, by decide⟩) [((readGpr m 10).getD 0, 8)] = _
    rw [view.gprs]
    rfl
  have secondEvent : observed s.pc first (slot ⟨1, by decide⟩) =
      siteEvent s.pc (slot ⟨1, by decide⟩) [(s.reg 10 + 8#64, 8)] := by
    change siteEvent s.pc (slot ⟨1, by decide⟩) [((readGpr first 10).getD 0 + 8#64, 8)] = _
    rw [projected.gprs]
    rfl
  rw [prefixRows, events_append (startPath.append countPath), events_append startPath,
    events_one startPath, events_one countPath, firstEvent, secondEvent,
    events_registerOnly alu (registerOnly_all (by decide +kernel))]
  rfl

end Snappy.Crc32c.RISCV64
