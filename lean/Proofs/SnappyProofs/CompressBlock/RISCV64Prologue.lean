import SnappyProofs.CompressBlock.RISCV64Cursor
import SnappyProofs.GetUncompressedLength.RISCV64Stack

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site StoreGrant)
open Snappy.ReadLength.RISCV64 (Event containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat stackAddress stackImmediate retireStackAdjust
  retireStackStore savedStackMachine savedStackMachine_frame)
open Snappy.Compress.RISCV64.Encoder

set_option maxRecDepth 65536

def savedRegisters : List Reg := [9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def reserveSite : Site := ⟨0, .compressed 0x711d, .C_ADDI16SP (-6)⟩

private theorem reserveChecked : siteAt reserveSite.offset = some reserveSite := rfl

private theorem adjustedStack (start : Call) :
    start.view.reg 2 + (((-6 : BitVec 6) ++ 0#4).signExtend 12).signExtend 64 = start.stackRegion.base := by
  have delta : (((-6 : BitVec 6) ++ 0#4).signExtend 12).signExtend 64 = -96#64 := by decide +kernel
  rw [delta]
  change start.view.reg 2 + (-96#64) = start.view.reg 2 - 96#64
  bv_omega

private theorem reserveRetires {start : Call} (entry : Entry image start) : ∃ c : Cursor start,
    Retirement image start.code (Snappy.ReadLength.RISCV64.site start.code 0 2) start.machine c.machine ∧
    c.cpu = (start.view.put 2 start.stackRegion.base).advance 2 ∧ c.memory = start.memory := by
  let initial := startCursor entry
  obtain ⟨final, ran, regs, ram, system⟩ := retireStackAdjust start.machine start.view entry.registers (-6)
  rw [adjustedStack start] at regs
  have pc : initial.cpu.pc = start.code + BitVec.ofNat 64 reserveSite.offset := by
    change start.view.pc = start.code + 0#64
    rw [BitVec.add_zero]
    exact entry.pc
  have trace := initial.retire entry reserveChecked pc ran
  have history := initial.history.extend trace (initial.observedScope entry reserveChecked pc (scopeDataEmpty rfl))
  let c := initial.advance regs system ram history
  have event : observed initial.cpu reserveSite = Snappy.ReadLength.RISCV64.site start.code 0 2 := by
    change Snappy.ReadLength.RISCV64.instructionFetch start.view.pc 2 ++ [] = _
    simp [entry.pc, Snappy.ReadLength.RISCV64.site]
  exact ⟨c, event ▸ trace, rfl, rfl⟩

def frameCPU (start : Call) (count : Nat) : CPU :=
  (start.view.put 2 start.stackRegion.base).advance (2 * (count + 1))

def frameAddress (start : Call) (i : Nat) : Addr := start.stackRegion.base + BitVec.ofNat 64 (8 * i)

def frameMemory (start : Call) (count : Nat) : Memory :=
  (List.range count).foldl (fun m i =>
    m.write64 (frameAddress start i) (start.view.reg savedRegisters[i]!)) start.memory

def frameSaveEvent (start : Call) (i : Nat) : Event :=
  Snappy.ReadLength.RISCV64.site start.code (2 * (i + 1)) 2 [⟨.write, frameAddress start i, 8⟩]

private def saveSite (i : Fin 11) : Site := (sites[i.val + 1]?).getD reserveSite

private theorem saveSiteExact (i : Fin 11) :
    let site := saveSite i
    siteAt site.offset = some site ∧ site.offset = 2 * (i.val + 1) ∧ site.encoding.bytes.length = 2 ∧
    site.instruction = .C_SDSP (BitVec.ofNat 6 i.val, .Regidx savedRegisters[i.val]!) := by
  have bound := i.isLt
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
      i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 := by omega
  dsimp only
  rcases cases with k | k | k | k | k | k | k | k | k | k | k <;>
    simp only [saveSite, k] <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem frameCPU_advance (start : Call) (count : Nat) :
    (frameCPU start count).advance 2 = frameCPU start (count + 1) := by
  have size : 2 * (count + 1) + 2 = 2 * (count + 1 + 1) := by omega
  simp only [frameCPU, CPU.advance, BitVec.add_assoc, ← BitVec.ofNat_add, size]

theorem frameIn {start : Call} (entry : Entry image start) (i : Fin 12) {cpu : CPU}
    (stack : cpu.reg 2 = start.stackRegion.base) :
    stackAddress cpu (BitVec.ofNat 6 i.val) = frameAddress start i.val ∧
      start.stackRegion.contains (frameAddress start i.val) 8 ∧
      (frameAddress start i.val).toNat % 8 = 0 := by
  have encoded : ∀ j : Fin 12, (stackImmediate (BitVec.ofNat 6 j.val)).signExtend 64 =
      BitVec.ofNat 64 (8 * j.val) := by decide +kernel
  have bound := i.isLt
  have frame : start.stackRegion.valid := entry.regions _ (by simp)
  have inFrame : 8 * i.val + 8 ≤ start.stackRegion.size := by change _ ≤ 96; omega
  refine ⟨by simp only [stackAddress, stack, encoded i, frameAddress],
    containsOffset frame inFrame (by decide), ?_⟩
  rw [frameAddress, byteOffsetNat frame (by change _ < 96; omega)]
  have stackStart : start.stackRegion.base.toNat = (start.view.reg 2).toNat - 96 := by
    change (start.view.reg 2 - 96#64).toNat = _
    have below : (96#64 : Addr) ≤ start.view.reg 2 := by
      change 96 ≤ (start.view.reg 2).toNat
      exact entry.stackUnderflow
    rw [BitVec.toNat_sub_of_le below]
    rfl
  rw [stackStart]
  have aligned := entry.stackAlign
  have enough := entry.stackUnderflow
  omega

private theorem saveOne {start : Call} (entry : Entry image start) (c : Cursor start) (i : Fin 11)
    (control : c.cpu = frameCPU start i.val) (old : c.memory = frameMemory start i.val) :
    ∃ after : Cursor start, Retirement image start.code (frameSaveEvent start i.val) c.machine after.machine ∧
      after.cpu = frameCPU start (i.val + 1) ∧ after.memory = frameMemory start (i.val + 1) := by
  let site := saveSite i
  obtain ⟨found, offset, width, instruction⟩ := saveSiteExact i
  change siteAt site.offset = some site at found
  change site.offset = 2 * (i.val + 1) at offset
  change site.encoding.bytes.length = 2 at width
  change site.instruction = .C_SDSP (BitVec.ofNat 6 i.val, .Regidx savedRegisters[i.val]!) at instruction
  have pc : c.cpu.pc = start.code + BitVec.ofNat 64 site.offset := by
    rw [control, offset]
    simp [frameCPU, CPU.advance, CPU.put, entry.pc]
  have stack : c.cpu.reg 2 = start.stackRegion.base := by
    rw [control]
    simp [frameCPU, CPU.advance, CPU.put, CPU.reg]
  obtain ⟨address, inside, aligned⟩ := frameIn entry ⟨i.val, by have bound := i.isLt; omega⟩ stack
  let seed := setNextPC c.machine (c.cpu.advance 2).pc
  let encoded := BitVec.ofNat 6 i.val
  let src := savedRegisters[i.val]!
  have mode := c.system.trans (SystemRegistersAgree.setNextPC c.machine (c.cpu.advance 2).pc)
  have permission := entry.grants.write seed c.memory (frameAddress start i.val) 8 mode
    c.permissions (.inr (.inr (.inr inside))) (.inr ⟨.inr (.inr rfl), aligned⟩)
  rw [← address] at permission
  have physical : StoreGrant seed (stackAddress c.cpu encoded) 8 :=
    ⟨permission.data, permission.physical, permission.ordinary⟩
  obtain ⟨ran, regs, ram, state⟩ := retireStackStore c.machine c.cpu c.memory c.registers c.ram encoded src
    permission.bare physical
  have side : Writable start (stackAddress c.cpu encoded) 8 := by
    rw [address]
    exact .inr (.inr (.inr inside))
  have physicalStep :
      (retireScalar site.encoding.bytes.length site.instruction).run c.machine =
        .ok true (savedStackMachine c.machine c.cpu encoded src) := by
    rw [width, instruction]
    exact ran
  have retired := c.retire entry found pc physicalStep
  have scope : DataScoped start c.cpu site := scopeDataWrite (by rw [instruction]; rfl) side
  have history := c.history.extend retired (c.observedScope entry found pc scope)
  let after := c.write64 entry side regs state ram (savedStackMachine_frame c.machine c.cpu encoded src) history
  have event : observed c.cpu site = frameSaveEvent start i.val := by
    unfold observed frameSaveEvent Snappy.ReadLength.RISCV64.site
    rw [pc, offset, width, instruction]
    change _ ++ ([⟨.write, stackAddress c.cpu encoded, 8⟩] : Event) = _
    rw [address]
  refine ⟨after, event ▸ retired, ?_, ?_⟩
  · change c.cpu.advance 2 = _
    rw [control, frameCPU_advance]
  · have noSP : src ≠ 2 := by
      have checked : ∀ j : Fin 11, savedRegisters[j.val]! ≠ 2#5 := by decide +kernel
      exact checked i
    have reg : c.cpu.reg src = start.view.reg src := by
      rw [control]
      simp [frameCPU, CPU.advance, CPU.put, CPU.reg, show src ≠ 2#5 from noSP]
    change c.memory.write64 (stackAddress c.cpu encoded) (c.cpu.reg src) = _
    rw [old, address, reg]
    unfold frameMemory
    rw [List.range_succ, List.foldl_append]
    rfl

/-- Executes the actual stack allocation and all eleven saved-register
writes, yielding their exact values and chronological byte-access trace. -/
theorem frameReplay {start : Call} (entry : Entry image start) : ∃ c : Cursor start,
    Path image start.code
      (Snappy.ReadLength.RISCV64.site start.code 0 2 :: (List.range 11).map (frameSaveEvent start))
      start.machine c.machine ∧ c.cpu = frameCPU start 11 ∧ c.memory = frameMemory start 11 := by
  obtain ⟨initial, reserved, cpu, mem⟩ := reserveRetires entry
  have replay (remaining index : Nat) (endAt : index + remaining = 11) (c : Cursor start)
      (v : c.cpu = frameCPU start index) (m : c.memory = frameMemory start index) : ∃ final : Cursor start,
      Path image start.code ((List.range' index remaining).map (frameSaveEvent start))
        c.machine final.machine ∧ final.cpu = frameCPU start 11 ∧ final.memory = frameMemory start 11 := by
    induction remaining generalizing index c with
    | zero =>
      have finished : index = 11 := by omega
      subst index
      exact ⟨c, .done _, v, m⟩
    | succ more ih =>
      have small : index < 11 := by omega
      obtain ⟨next, ran, saved, written⟩ := saveOne entry c ⟨index, small⟩ v m
      obtain ⟨finish, path, nextCPU, nextMemory⟩ := ih (index + 1) (by omega) next saved written
      refine ⟨finish, ?_, nextCPU, nextMemory⟩
      simp only [List.range'_succ, List.map_cons]
      exact .next ran path
  obtain ⟨final, done, finalCPU, finalMemory⟩ := replay 11 0 rfl initial cpu mem
  refine ⟨final, ?_, finalCPU, finalMemory⟩
  rw [List.range_eq_range']
  exact .next reserved done

end Snappy.CompressBlock.RISCV64
