import SnappyProofs.Crc32c.RISCV64Setup
import SnappyProofs.Crc32c.RISCV64Loop
import SnappyProofs.Crc32c.RISCV64Finish

noncomputable section

namespace Snappy.Crc32c.RISCV64

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar

def linkedSites (bytes : Nat) : List Site := setupPath ++ (loopSites bytes ++ suffixSites)

theorem linked_length (bytes : Nat) : (linkedSites bytes).length = 11 * bytes + 22 := by
  simp only [linkedSites, List.length_append, loop_sites_length]
  change 8 + (11 * bytes + 1 + 13) = _
  omega

structure CallInput (m : RegisterMachine) (memory : Memory) (s : CPU) (bytes : ByteArray) : Prop where
  regs : RegistersAgree m s
  ram : RAMAgrees memory m
  profile : DecodeProfile m
  bare : BareMachine m
  code : CallCode m memory s.pc
  data : DataPolicy m memory s
  extent : bytes.size = (payloadCount memory s).toNat
  noWrap : (payloadStart memory s).toNat + bytes.size < 2^64
  payload : Payload memory (payloadStart memory s) bytes.data.toList
  destWritable : memory.canWrite (s.reg 11) 8 = true
  codeSeparate : CodeOutputDisjoint s.pc (s.reg 11)
  raAligned : (s.reg 1).getLsbD 0 = false

def Preserved (s t : CPU) : Prop :=
  ∀ r : Reg, r ≠ 5 → r ≠ 6 → r ≠ 10 → r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 15 → r ≠ 16 →
    t.reg r = s.reg r

def maskedOutput (bytes : ByteArray) : Addr :=
  (EthLib.Networking.Snappy.maskedCrc bytes).toBitVec.setWidth 64

def schedule (memory : Memory) (initial : CPU) (bytes : ByteArray) : List Event :=
  setupEvents initial ++ (loopEvents initial.pc (payloadStart memory initial) 0xffffffff#32 bytes.data.toList ++
    suffixEvents initial.pc (initial.reg 11))

structure CallResult (m after : RegisterMachine) (memory : Memory) (s final : CPU) (bytes : ByteArray) : Prop where
  runs : FetchedRun s.pc m (linkedSites bytes.size) after
  regs : RegistersAgree after final
  pc : final.pc = s.reg 1
  status : final.reg 10 = 0
  kept : Preserved s final
  mem : after.mem = (putByteList m (storeBytes (n := 8) (s.reg 11) (maskedOutput bytes))).mem
  sys : SystemRegistersAgree m after
  trace : events s.pc m (linkedSites bytes.size) = schedule memory s bytes

private theorem unmask_return (address : Addr) (even : address.getLsbD 0 = false) :
    address &&& ~~~(1#64) = address := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i within
  have positive : decide (0 < 64) = true := by decide
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_one, decide_eq_true within,
    positive, Bool.true_and]
  by_cases lowest : i = 0
  · subst i
    have bit := (BitVec.getLsbD_eq_getElem within).symm.trans even
    simp [bit]
  · simp [lowest]

set_option maxHeartbeats 4000000 in
theorem call {m : RegisterMachine} {memory : Memory} {s : CPU} {bytes : ByteArray}
    (entry : CallInput m memory s bytes) :
    ∃ after final, CallResult m after memory s final bytes := by
  let started := loopEntry memory s
  obtain ⟨ready, setupRun, readyView, readyMem, readySys, readyTrace⟩ := fetched_setup m s memory entry.regs entry.ram
    entry.profile entry.bare entry.code entry.data
  obtain ⟨seed, secondSeed⟩ := setup_crc memory s
  have seed : started.reg 15 = 0xffffffff#64 := seed
  have secondSeed : started.reg 16 = 0xffffffff#64 := secondSeed
  have cursor : started.reg 12 = payloadStart memory s := setup_cursor memory s
  have range : 0 + bytes.data.toList.length = (payloadCount memory s).toNat := by
    simp only [Nat.zero_add, Array.length_toList]
    exact entry.extent
  have bound : (started.reg 13).toNat = (started.reg 12).toNat + bytes.data.toList.length := by
    change ((loopEntry memory s).reg 13).toNat = _
    rw [setup_limit, cursor, BitVec.toNat_add, ← entry.extent, Nat.mod_eq_of_lt entry.noWrap]
    simp only [Array.length_toList]
    rfl
  have loopCRC : ((started.reg 15).setWidth 32).setWidth 64 = started.reg 15 := by
    rw [seed]
    decide +kernel
  have readyInput : LoopInput m ready memory s started 0 bytes.data.toList := ⟨readyView, readySys,
    ram_after entry.ram readyMem, setup_pc memory s, range, by simpa using cursor,
    bound, setup_table memory s, cursor.symm ▸ entry.payload, loopCRC⟩
  obtain ⟨stopped, cpu, ended⟩ := fetched_loop entry.code entry.profile entry.bare entry.data readyInput
  have keptSeed : cpu.reg 16 = 0xffffffff#64 :=
    (ended.keeps 16 (by decide) (by decide) (by decide)).trans secondSeed
  have crc : cpu.reg 15 =
      (bytes.data.toList.foldl SnappyProofs.Crc32c.linkedTableStep 0xffffffff#32).setWidth 64 := by
    rw [ended.crc, seed]
    rfl
  have normalized : ((cpu.reg 15).setWidth 32).setWidth 64 = cpu.reg 15 := by
    rw [crc]
    simp
  have dest : cpu.reg 11 = s.reg 11 :=
    (ended.keeps 11 (by decide) (by decide) (by decide)).trans
      (setup_keeps memory s 11 (by decide) (by decide) (by decide) (by decide) (by decide))
  have returnReg : cpu.reg 1 = s.reg 1 :=
    (ended.keeps 1 (by decide) (by decide) (by decide)).trans
      (setup_keeps memory s 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨after, suffix, resultView, resultMem, resultSys, tailTrace⟩ :=
    fetched_finish entry.code entry.profile entry.bare entry.data ended.regs ended.same ended.ram
      ended.pc dest entry.codeSeparate entry.destWritable
  have path : FetchedRun s.pc m (linkedSites bytes.size) after := by
    unfold linkedSites
    rw [← show bytes.data.toList.length = bytes.size from Array.length_toList]
    exact setupRun.append (ended.path.append suffix)
  refine ⟨after, finalView cpu, path, resultView, ?_, final_status cpu, ?_, ?_,
    ended.same.trans resultSys, ?_⟩
  · rw [final_pc, returnReg, unmask_return _ entry.raAligned]
  · intro r a b c d e f g h
    exact (finish_keeps cpu r a b c g).trans
      ((ended.keeps r a d g).trans (setup_keeps memory s r d e f g h))
  · rw [resultMem, mask_value cpu keptSeed normalized, crc]
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    rw [SnappyProofs.Crc32c.linked_table_maskedCrc]
    exact same_input_memory _ _ _ (ended.mem.trans readyMem)
  · unfold linkedSites schedule
    rw [← show bytes.data.toList.length = bytes.size from Array.length_toList]
    rw [events_append setupRun, events_append ended.path, readyTrace, ended.trace, tailTrace, cursor, seed]
    rfl

end Snappy.Crc32c.RISCV64
