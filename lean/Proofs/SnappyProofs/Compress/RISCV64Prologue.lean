import SnappyProofs.Compress.RISCV64Cursor
import SnappyProofs.ReadLength.RISCV64Alignment
import SnappyProofs.GetUncompressedLength.RISCV64Stack

noncomputable section

namespace Snappy.Compress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat stackAddress stackImmediate retireStackAdjust retireStackStore savedStackMachine_frame)

def preservedWords : List Reg := [1, 9, 18, 19, 20, 21, 22, 23, 24]

def reserveSite : Site := ⟨0, .compressed 0x7159, .C_ADDI16SP (-7)⟩

theorem reserveChecked : siteAt reserveSite.1 = some reserveSite := rfl

theorem adjustedStack {start : Invocation} {image : Encoder.Image} (entry : Entry image start) :
    start.view.reg 2 + (((-7 : BitVec 6) ++ 0#4).signExtend 12).signExtend 64 = start.place.stack.base := by
  rw [entry.stackTop]
  have delta : (((-7 : BitVec 6) ++ 0#4).signExtend 12).signExtend 64 = -112#64 := by decide +kernel
  rw [delta]
  simp [Placement.stackAt, Placement.stack, BitVec.add_assoc]

theorem reserveRetires {start : Invocation} {image : Encoder.Image} (entry : Entry image start) : ∃ cursor : Cursor start,
    Encoder.Retirement wrapperImage start.place.code
      (Snappy.ReadLength.RISCV64.site start.place.code 0 2) start.machine cursor.machine ∧
    cursor.cpu = (start.view.put 2 start.place.stack.base).advance 2 ∧ cursor.memory = start.memory := by
  let initial := startCursor entry
  obtain ⟨final, ran, regs, ram, system⟩ := retireStackAdjust start.machine start.view entry.registers (-7)
  rw [adjustedStack entry] at regs
  let cursor := initial.advance regs system ram
  have pc : initial.cpu.pc = start.place.code + BitVec.ofNat 64 reserveSite.1 := by
    simpa [initial, startCursor, reserveSite] using entry.pc
  have trace := cursorRetires entry initial reserveChecked pc ran
  have event : observed initial.cpu reserveSite = Snappy.ReadLength.RISCV64.site start.place.code 0 2 := by
    change Snappy.ReadLength.RISCV64.instructionFetch start.view.pc 2 ++ [] = _
    simp [entry.pc, Snappy.ReadLength.RISCV64.site]
  exact ⟨cursor, event ▸ trace, rfl, rfl⟩

def saveIndex (i : Fin 9) : Site := (sites[i.val + 1]?).getD reserveSite

private theorem saveIndexExact (i : Fin 9) :
    let site := saveIndex i
    siteAt site.1 = some site ∧ site.1 = 2 * (i.val + 1) ∧ site.2.1.bytes.length = 2 ∧
    site.2.2 = .C_SDSP (BitVec.ofNat 6 i.val, .Regidx preservedWords[i.val]!) := by
  have bound := i.isLt
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
      i.val = 6 ∨ i.val = 7 ∨ i.val = 8 := by omega
  dsimp only
  rcases cases with k | k | k | k | k | k | k | k | k <;>
    simp only [saveIndex, k] <;> exact ⟨rfl, rfl, rfl, rfl⟩

def frameSaveEvent (p : Placement) (i : Nat) : Event :=
  Snappy.ReadLength.RISCV64.site p.code (2 * (i + 1)) 2 [⟨.write, p.stackAt (8 * i), 8⟩]

def frameMemory (start : Invocation) (count : Nat) : Memory :=
  (List.range count).foldl (fun m i =>
    m.write64 (start.place.stackAt (8 * i)) (start.view.reg preservedWords[i]!)) start.memory

def frameCPU (start : Invocation) (count : Nat) : CPU :=
  (start.view.put 2 start.place.stack.base).advance (2 * (count + 1))

theorem frameCPU_advance (start : Invocation) (count : Nat) :
    (frameCPU start count).advance 2 = frameCPU start (count + 1) := by
  have size : 2 * (count + 1) + 2 = 2 * (count + 1 + 1) := by omega
  simp only [frameCPU, CPU.advance, BitVec.add_assoc, ← BitVec.ofNat_add, size]

theorem frameAddress {start : Invocation} {image : Encoder.Image} (entry : Entry image start) (i : Fin 14) {cpu : CPU}
    (stack : cpu.reg 2 = start.place.stack.base) :
    stackAddress cpu (BitVec.ofNat 6 i.val) = start.place.stackAt (8 * i.val) ∧
      start.place.fullStack.contains (start.place.stackAt (8 * i.val)) 8 ∧
      (start.place.stackAt (8 * i.val)).toNat % 8 = 0 := by
  have encoded : ∀ j : Fin 14, (stackImmediate (BitVec.ofNat 6 j.val)).signExtend 64 = BitVec.ofNat 64 (8 * j.val) := by
    decide +kernel
  have bound := i.isLt
  refine ⟨by simp only [stackAddress, stack, encoded i, Placement.stackAt, Placement.stack],
    stackWithin entry (by omega) (by decide), ?_⟩
  change (start.place.stack.base + BitVec.ofNat 64 (8 * i.val)).toNat % 8 = 0
  rw [byteOffsetNat (stackValid entry) (by change 8 * i.val < 112; omega)]
  change (start.place.stackBase.toNat + 8 * i.val) % 8 = 0
  have aligned := entry.alignment.2.1
  omega

theorem savePreserved {start : Invocation} {image : Encoder.Image} (entry : Entry image start) (cursor : Cursor start) (i : Fin 9)
    (control : cursor.cpu = frameCPU start i.val) (old : cursor.memory = frameMemory start i.val) :
    ∃ after : Cursor start, Encoder.Retirement wrapperImage start.place.code (frameSaveEvent start.place i.val)
      cursor.machine after.machine ∧ after.cpu = frameCPU start (i.val + 1) ∧
      after.memory = frameMemory start (i.val + 1) := by
  let site := saveIndex i
  obtain ⟨found, offset, width, instruction⟩ := saveIndexExact i
  change siteAt site.1 = some site at found
  change site.1 = 2 * (i.val + 1) at offset
  change site.2.1.bytes.length = 2 at width
  change site.2.2 = .C_SDSP (BitVec.ofNat 6 i.val, .Regidx preservedWords[i.val]!) at instruction
  have placed : cursor.cpu.pc = start.place.code + BitVec.ofNat 64 site.1 := by
    rw [control, offset]
    simp [frameCPU, CPU.advance, CPU.put, entry.pc]
  have stack : cursor.cpu.reg 2 = start.place.stack.base := by
    rw [control]
    simp [frameCPU, CPU.advance, CPU.put, CPU.reg]
  obtain ⟨address, inside, aligned⟩ := frameAddress entry ⟨i.val, by have bound := i.isLt; omega⟩ stack
  let seed := setNextPC cursor.machine (cursor.cpu.advance 2).pc
  let encoded := BitVec.ofNat 6 i.val
  let src := preservedWords[i.val]!
  have mode := cursor.system.trans (SystemRegistersAgree.setNextPC cursor.machine (cursor.cpu.advance 2).pc)
  have permission := entry.grants.write seed cursor.memory (start.place.stackAt (8 * i.val)) 8 mode
    cursor.permissions (Or.inl inside) (.inr ⟨.inr (.inr rfl), aligned⟩)
  rw [← address] at permission
  have physical : Snappy.Crc32c.RISCV64.StoreGrant seed (stackAddress cursor.cpu encoded) 8 :=
    ⟨permission.data, permission.physical, permission.ordinary⟩
  obtain ⟨ran, regs, ram, state⟩ := retireStackStore cursor.machine cursor.cpu cursor.memory cursor.registers
    cursor.ram encoded src permission.bare physical
  have insideAddress : start.place.fullStack.contains (stackAddress cursor.cpu encoded) 8 := by
    rw [address]
    exact inside
  let after := cursor.write64 (Cursor.stackByte entry insideAddress) regs state ram (savedStackMachine_frame cursor.machine cursor.cpu encoded src)
  have physicalStep : (retireScalar site.2.1.bytes.length site.2.2).run cursor.machine = .ok true after.machine := by
    rw [width, instruction]
    exact ran
  have retired := cursorRetires entry cursor found placed physicalStep
  have event : observed cursor.cpu site = frameSaveEvent start.place i.val := by
    unfold observed frameSaveEvent Snappy.ReadLength.RISCV64.site
    rw [placed, offset, width, instruction]
    change _ ++ ([⟨.write, stackAddress cursor.cpu encoded, 8⟩] : Event) = _
    rw [address]
  refine ⟨after, event ▸ retired, ?_, ?_⟩
  · change cursor.cpu.advance 2 = _
    rw [control, frameCPU_advance]
  · have noSP : src ≠ 2 := by
      have invariant : ∀ j : Fin 9, preservedWords[j.val]! ≠ 2#5 := by decide +kernel
      exact invariant i
    have reg : cursor.cpu.reg src = start.view.reg src := by
      rw [control]
      simp [frameCPU, CPU.advance, CPU.put, CPU.reg, show src ≠ 2#5 from noSP]
    change cursor.memory.write64 (stackAddress cursor.cpu encoded) (cursor.cpu.reg src) = _
    rw [old, address, reg]
    unfold frameMemory
    rw [List.range_succ, List.foldl_append]
    rfl

theorem frameReplay {start : Invocation} {image : Encoder.Image} (entry : Entry image start) : ∃ cursor : Cursor start,
    Encoder.Path wrapperImage start.place.code
      (Snappy.ReadLength.RISCV64.site start.place.code 0 2 :: (List.range 9).map (frameSaveEvent start.place))
      start.machine cursor.machine ∧ cursor.cpu = frameCPU start 9 ∧ cursor.memory = frameMemory start 9 := by
  obtain ⟨initial, reserved, cpu, mem⟩ := reserveRetires entry
  have replay (remaining cursorIndex : Nat) (endAt : cursorIndex + remaining = 9) (c : Cursor start)
      (v : c.cpu = frameCPU start cursorIndex) (m : c.memory = frameMemory start cursorIndex) : ∃ final : Cursor start,
      Encoder.Path wrapperImage start.place.code ((List.range' cursorIndex remaining).map (frameSaveEvent start.place))
        c.machine final.machine ∧ final.cpu = frameCPU start 9 ∧ final.memory = frameMemory start 9 := by
    induction remaining generalizing cursorIndex c with
    | zero =>
      have finished : cursorIndex = 9 := by omega
      subst cursorIndex
      exact ⟨c, .done _, v, m⟩
    | succ more ih =>
      have small : cursorIndex < 9 := by omega
      obtain ⟨next, ran, saved, written⟩ := savePreserved entry c ⟨cursorIndex, small⟩ v m
      obtain ⟨finish, path, nextCPU, nextMemory⟩ := ih (cursorIndex + 1) (by omega) next saved written
      rw [List.range'_succ, List.map_cons]
      exact ⟨finish, .next ran path, nextCPU, nextMemory⟩
  obtain ⟨cursor, path, v, m⟩ := replay 9 0 rfl initial cpu mem
  rw [List.range_eq_range']
  exact ⟨cursor, .next reserved path, v, m⟩

end Snappy.Compress.RISCV64
