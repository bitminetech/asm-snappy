import SnappyProofs.Crc32c.RISCV64Arithmetic
import SnappyProofs.Crc32c.RISCV64Store
import SnappyProofs.Crc32c.RISCV64Word
import SnappyProofs.Crc32c.RISCV64Trace

noncomputable section

namespace Snappy.Crc32c.RISCV64

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar
open SnappyProofs.Crc32c (maskWord)

def maskPlan : List Arithmetic :=
  [.xor 15 15 16, .right 5 15 15, .left 6 15 17, .or 5 5 6, .upper 6 0x14506 false,
   .immediate 6 6 0xd5b, .compressedLeft 6 3, .compressedAdd 5 6,
   .compressedLeft 5 32, .right 5 5 32]

def maskedView (s : CPU) : CPU := maskPlan.foldl Arithmetic.result s

def statusView (s : CPU) : CPU := (Arithmetic.loadImmediate 10 0).result ((maskedView s).advance 4)

def finalView (s : CPU) : CPU := returnView (statusView s)

def maskSites : List Site := (sites.drop 19).take 10

def suffixSites : List Site := sites.drop 19

def suffixEvents (base output : Addr) : List Event :=
  maskSites.map (siteEvent base ·) ++
    ([siteEvent base (slot ⟨29, by decide⟩) [] [(output, 8)]] ++
      [siteEvent base (slot ⟨30, by decide⟩), siteEvent base (slot ⟨31, by decide⟩)])

theorem mask_pc (s : CPU) : (maskedView s).pc = s.pc + 34#64 := by
  simp [maskedView, maskPlan, Arithmetic.result, CPU.advance, CPU.put, BitVec.add_assoc]

theorem mask_value (s : CPU) (seed : s.reg 16 = 0xffffffff#64)
    (normalized : ((s.reg 15).setWidth 32).setWidth 64 = s.reg 15) :
    (maskedView s).reg 5 = (maskWord ((s.reg 15).setWidth 32)).setWidth 64 := by
  have extracted : (maskedView s).reg 5 =
      let crc := s.reg 15 ^^^ 0xffffffff#64
      let rotated := (crc >>> 15) ||| (crc <<< 17)
      ((rotated + 0xa282ead8#64) <<< 32) >>> 32 := by
    change s.gprs 16#5 = 0xffffffff#64 at seed
    simp [maskedView, maskPlan, Arithmetic.result, CPU.advance, CPU.put, CPU.reg,
      upperValue, upperOffset, seed, BitVec.add_comm]
  rw [extracted]
  have math := suffix_word ((s.reg 15).setWidth 32)
  rw [normalized] at math
  exact math

theorem final_status (s : CPU) : (finalView s).reg 10 = 0 := rfl

set_option maxHeartbeats 1200000 in
theorem finish_keeps (s : CPU) (r : Reg)
    (five : r ≠ 5) (six : r ≠ 6) (ten : r ≠ 10) (fifteen : r ≠ 15) :
    (finalView s).reg r = s.reg r := by
  change r ≠ 5#5 at five
  change r ≠ 6#5 at six
  change r ≠ 10#5 at ten
  change r ≠ 15#5 at fifteen
  simp [finalView, statusView, maskedView, maskPlan, returnView, Arithmetic.result,
    CPU.advance, CPU.put, CPU.reg, five, six, ten, fifteen]

theorem final_pc (s : CPU) : (finalView s).pc = (s.reg 1) &&& ~~~(1#64) := by
  have preserved := finish_keeps s 1 (by decide) (by decide) (by decide) (by decide)
  have project (cpu : CPU) : (returnView cpu).pc = (returnView cpu).reg 1 &&& ~~~(1#64) := rfl
  exact (project (statusView s)).trans (congrArg (fun link => link &&& ~~~(1#64)) preserved)

theorem same_input_memory (bytes : List (Nat × BitVec 8))
    (a b : RegisterMachine) (same : a.mem = b.mem) :
    (putByteList a bytes).mem = (putByteList b bytes).mem := by
  induction bytes generalizing a b with
  | nil => exact same
  | cons item tail ih =>
    obtain ⟨address, value⟩ := item
    change (putByteList {a with mem := a.mem.insert address value} tail).mem =
      (putByteList {b with mem := b.mem.insert address value} tail).mem
    apply ih
    rw [same]

set_option maxHeartbeats 4000000 in
theorem fetched_finish {entry m : RegisterMachine} {memory : Memory} {initial s : CPU}
    (code : CallCode entry memory initial.pc) (profile : DecodeProfile entry) (bare : BareMachine entry)
    (policy : DataPolicy entry memory initial)
    (view : RegistersAgree m s) (same : SystemRegistersAgree entry m) (ram : RAMAgrees memory m)
    (pc : s.pc = initial.pc + 56#64) (dest : s.reg 11 = initial.reg 11)
    (disjoint : CodeOutputDisjoint initial.pc (initial.reg 11))
    (writable : memory.canWrite (initial.reg 11) 8 = true) :
    ∃ after, FetchedRun initial.pc m suffixSites after ∧ RegistersAgree after (finalView s) ∧
      after.mem = (putByteList m (storeBytes (n := 8) (initial.reg 11) ((maskedView s).reg 5))).mem ∧
      SystemRegistersAgree m after ∧ events initial.pc m suffixSites = suffixEvents initial.pc (initial.reg 11) := by
  obtain ⟨masked, maskPath, maskedViewAgree, maskedMem, maskedSys⟩ :=
    fetch_arithmetic entry memory initial.pc code profile bare maskSites maskPlan 56
      (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩)
      (fun _ member => List.mem_of_mem_drop (List.mem_of_mem_take member)) rfl m s view same pc ram
  let ready := maskedView s
  have storePC : ready.pc = initial.pc + 90#64 := by
    change (maskedView s).pc = _
    rw [mask_pc, pc, BitVec.add_assoc]
    rfl
  have destAddr : outputAddress ready = initial.reg 11 := dest
  have storeSeed := seeded_keeps (same.trans maskedSys) (ready.advance 4).pc
  have storeReady : OutputStoreGrant masked ready memory := by
    refine ⟨bare_after bare storeSeed, ?_, ?_⟩
    · rw [destAddr]
      exact policy.output _ storeSeed
    · rw [destAddr]
      exact writable
  let stored := storedMachine masked ready
  obtain ⟨storePath, storeView, storeRAM, rawStored, storeSys⟩ := fetched_store
    (s := ready) code profile bare maskedViewAgree (same.trans maskedSys) (ram_after ram maskedMem)
    storePC storeReady
  let afterStore := ready.advance 4
  let changed := memory.write64 (outputAddress ready) (ready.reg 5)
  have newCode : CallCode entry changed initial.pc := by
    change CallCode entry (memory.write64 (outputAddress ready) (ready.reg 5)) initial.pc
    rw [destAddr]
    exact code.after_store disjoint _
  have statusPC : afterStore.pc = initial.pc + 94#64 := by
    change ready.pc + 4#64 = _
    rw [storePC, BitVec.add_assoc]
    rfl
  obtain ⟨status, statusPath, statusRegs, statusMem, statusSys⟩ :=
    fetch_arithmetic entry changed initial.pc newCode profile bare [slot ⟨30, by decide⟩]
      [.loadImmediate 10 0] 94 (by exact ⟨rfl, True.intro⟩)
      (by intro site member; have e := List.mem_singleton.mp member; subst site; exact slot_mem _)
      rfl stored afterStore storeView (same.trans (maskedSys.trans storeSys)) statusPC storeRAM
  have returnPC : (statusView s).pc = initial.pc + 96#64 := by
    change afterStore.pc + 2#64 = _
    rw [statusPC, BitVec.add_assoc]
    rfl
  obtain ⟨final, ret, regs, returnedMem, retSys⟩ :=
    fetch_return (s := statusView s) newCode profile bare statusRegs
      (same.trans (maskedSys.trans (storeSys.trans statusSys))) (ram_after storeRAM statusMem) returnPC
  refine ⟨final, maskPath.append (storePath.append (statusPath.append ret)), regs, ?_,
    maskedSys.trans (storeSys.trans (statusSys.trans retSys)), ?_⟩
  · rw [returnedMem, statusMem, rawStored, destAddr]
    exact same_input_memory _ _ _ maskedMem
  · have layout : suffixSites = maskSites ++
        ([slot ⟨29, by decide⟩] ++ ([slot ⟨30, by decide⟩] ++ [slot ⟨31, by decide⟩])) := rfl
    have storeEvent : observed initial.pc masked (slot ⟨29, by decide⟩) =
        siteEvent initial.pc (slot ⟨29, by decide⟩) [] [(initial.reg 11, 8)] := by
      change siteEvent initial.pc (slot ⟨29, by decide⟩) [] [((readGpr masked 11).getD 0, 8)] = _
      rw [maskedViewAgree.gprs]
      change siteEvent initial.pc (slot ⟨29, by decide⟩) [] [(outputAddress ready, 8)] = _
      rw [destAddr]
    rw [layout, events_append maskPath, events_append storePath, events_append statusPath,
      events_one storePath, storeEvent,
      events_registerOnly maskPath (registerOnly_all (by decide +kernel)),
      events_registerOnly statusPath (registerOnly_all (by decide +kernel)),
      events_registerOnly ret (registerOnly_all (by decide +kernel))]
    rfl


end Snappy.Crc32c.RISCV64
