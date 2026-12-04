import SnappyProofs.FrameUncompress.RISCV64Cursor
import SnappyProofs.GetUncompressedLength.RISCV64Stack

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.ReadLength.RISCV64 (Event containsOffset)
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat stackAddress stackImmediate retireStackAdjust retireStackStore savedStackMachine_frame)

def preservedWords : List Reg := [1, 9, 18, 19, 20, 21, 22, 23, 24]
def reserveSite : Site := ⟨0, .compressed 0x7119, .C_ADDI16SP (-8)⟩

def frameView (start : Invocation) (count : Nat) : CPU :=
  (start.view.put 2 start.place.stack).advance (2 * (count + 1))

def frameMemory (start : Invocation) (count : Nat) : Memory :=
  (List.range count).foldl (fun m i => m.write64 (start.place.stack + BitVec.ofNat 64 (8 * i))
    (start.view.reg preservedWords[i]!)) start.memory

def frameSave (p : Placement) (i : Nat) : Event :=
  Snappy.ReadLength.RISCV64.site p.code (2 * (i + 1)) 2 [⟨.write, p.stack + BitVec.ofNat 64 (8 * i), 8⟩]

def frameEvents (p : Placement) : List Event :=
  Snappy.ReadLength.RISCV64.site p.code 0 2 :: (List.range 9).map (frameSave p)

private theorem viewAdvance (start : Invocation) (count : Nat) : (frameView start count).advance 2 = frameView start (count + 1) := by
  have size : 2 * (count + 1) + 2 = 2 * (count + 1 + 1) := by omega
  simp only [frameView, CPU.advance, BitVec.add_assoc, ← BitVec.ofNat_add, size]

private theorem adjustedStack {start : Invocation} (entry : Entry start) :
    start.view.reg 2 + (((-8 : BitVec 6) ++ 0#4).signExtend 12).signExtend 64 = start.place.stack := by
  rw [entry.stackArg]
  have delta : (((-8 : BitVec 6) ++ 0#4).signExtend 12).signExtend 64 = -128#64 := by decide +kernel
  rw [delta]
  bv_omega

private theorem reserveFrame {start : Invocation} (entry : Entry start) : ∃ cursor : Cursor start,
    Retires start.place.code (Snappy.ReadLength.RISCV64.site start.place.code 0 2) start.machine cursor.machine ∧
    cursor.cpu = frameView start 0 ∧ cursor.memory = frameMemory start 0 := by
  let cursor := initialCursor entry
  obtain ⟨m, executed, registers, memory, system⟩ := retireStackAdjust start.machine start.view entry.registers (-8)
  rw [adjustedStack entry] at registers
  let ready := cursor.readOnly registers system memory
  have pc : cursor.cpu.pc = start.place.code + BitVec.ofNat 64 reserveSite.offset := by
    change start.view.pc = start.place.code + 0#64
    simpa only [BitVec.add_zero] using entry.pc
  have aligned := offsetEven entry (offset := reserveSite.offset) (by decide)
  rw [← pc] at aligned
  have trace := cursor.retire entry (site := reserveSite) rfl pc aligned executed
  have exactly : wrapperObserved cursor.cpu reserveSite = Snappy.ReadLength.RISCV64.site start.place.code 0 2 := by
    change Snappy.ReadLength.RISCV64.instructionFetch start.view.pc 2 ++ [] = _
    simp [entry.pc, Snappy.ReadLength.RISCV64.site]
  exact ⟨ready, exactly ▸ trace, rfl, rfl⟩

def saveSite (i : Fin 9) : Site := (sites[i.val + 1]?).getD reserveSite

private theorem saveSiteExact (i : Fin 9) :
    let site := saveSite i
    siteAt site.offset = some site ∧ site.offset = 2 * (i.val + 1) ∧ site.encoding.bytes.length = 2 ∧
    site.instruction = .C_SDSP (BitVec.ofNat 6 i.val, .Regidx preservedWords[i.val]!) := by
  have bound := i.isLt
  have which : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
      i.val = 6 ∨ i.val = 7 ∨ i.val = 8 := by omega
  dsimp only
  rcases which with k | k | k | k | k | k | k | k | k <;>
    simp only [saveSite, k] <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem saveRegister {start : Invocation} (entry : Entry start) (cursor : Cursor start) (i : Fin 9)
    (cursorAt : cursor.cpu = frameView start i.val) (history : cursor.memory = frameMemory start i.val) :
    ∃ after : Cursor start, Retires start.place.code (frameSave start.place i.val) cursor.machine after.machine ∧
      after.cpu = frameView start (i.val + 1) ∧ after.memory = frameMemory start (i.val + 1) := by
  let site := saveSite i
  obtain ⟨found, offset, width, instruction⟩ := saveSiteExact i
  change siteAt site.offset = some site at found
  change site.offset = 2 * (i.val + 1) at offset
  change site.encoding.bytes.length = 2 at width
  change site.instruction = .C_SDSP (BitVec.ofNat 6 i.val, .Regidx preservedWords[i.val]!) at instruction
  have atPC : cursor.cpu.pc = start.place.code + BitVec.ofNat 64 site.offset := by
    rw [cursorAt, offset]
    simp [frameView, CPU.advance, CPU.put, entry.pc]
  have stack : cursor.cpu.reg 2 = start.place.stack := by
    rw [cursorAt]
    simp [frameView, CPU.advance, CPU.put, CPU.reg]
  let slot := BitVec.ofNat 6 i.val
  let r := preservedWords[i.val]!
  let dest := start.place.stack + BitVec.ofNat 64 (8 * i.val)
  have immediate : ∀ j : Fin 9, (stackImmediate (BitVec.ofNat 6 j.val)).signExtend 64 =
      BitVec.ofNat 64 (8 * j.val) := by decide +kernel
  have address : stackAddress cursor.cpu slot = dest := by simp only [stackAddress, stack, slot, immediate i, dest]
  have belongs : start.place.frame ∈ start.place.mutable := by simp [Placement.mutable]
  have area := entryMutable entry belongs
  have limit := i.isLt
  have inside := containsOffset area (offset := 8 * i.val) (width := 8) (by change _ ≤ 128; omega) (by decide)
  have aligned : dest.toNat % 8 = 0 := by
    change (start.place.frame.base + BitVec.ofNat 64 (8 * i.val)).toNat % 8 = 0
    rw [byteOffsetNat area (by change 8 * i.val < 128; omega)]
    have initial := entry.stackAlign
    change (start.place.stack.toNat + 8 * i.val) % 8 = 0
    omega
  let seed := setNextPC cursor.machine (cursor.cpu.advance 2).pc
  have mode := cursor.system.trans (SystemRegistersAgree.setNextPC cursor.machine (cursor.cpu.advance 2).pc)
  have granted := entry.grants.write seed cursor.memory dest 8 mode cursor.grantsStable ⟨_, belongs, inside⟩
    (.inr (.inr ⟨rfl, aligned⟩))
  rw [← address] at granted
  obtain ⟨actual, regs, ram, effect⟩ := retireStackStore cursor.machine cursor.cpu cursor.memory cursor.registers
    cursor.ram slot r granted.bare ⟨granted.data, granted.physical, granted.ordinary⟩
  have slice : start.place.frame.contains (stackAddress cursor.cpu slot) 8 := address.symm ▸ inside
  let after := cursor.storeWord entry belongs slice regs ram effect (savedStackMachine_frame cursor.machine cursor.cpu slot r)
  have step : (retireScalar site.encoding.bytes.length site.instruction).run cursor.machine = .ok true after.machine := by
    rw [width, instruction]
    exact actual
  have even := offsetEven entry (offset := site.offset) (by rw [offset]; omega)
  rw [← atPC] at even
  have retired := cursor.retire entry found atPC even step
  have event : wrapperObserved cursor.cpu site = frameSave start.place i.val := by
    unfold wrapperObserved frameSave Snappy.ReadLength.RISCV64.site
    rw [atPC, offset, width, instruction]
    change _ ++ ([⟨.write, stackAddress cursor.cpu slot, 8⟩] : Event) = _
    rw [address]
  refine ⟨after, event ▸ retired, ?_, ?_⟩
  · change cursor.cpu.advance 2 = _
    rw [cursorAt, viewAdvance]
  · have notStack : r ≠ 2 := by
      have checked : ∀ j : Fin 9, preservedWords[j.val]! ≠ 2#5 := by decide +kernel
      exact checked i
    have value : cursor.cpu.reg r = start.view.reg r := by
      rw [cursorAt]
      change (start.view.put 2 start.place.stack).reg r = _
      rw [reg_put]
      by_cases zero : r = 0
      · rw [ite_eq_left zero, zero, reg_zero]
      · rw [ite_eq_right zero, ite_eq_right notStack]
    change cursor.memory.write64 (stackAddress cursor.cpu slot) (cursor.cpu.reg r) = _
    rw [history, address, value]
    unfold frameMemory
    rw [List.range_succ, List.foldl_append]
    rfl

theorem frameReplay {start : Invocation} (entry : Entry start) : ∃ final : Cursor start,
    Path start.place.code (frameEvents start.place) start.machine final.machine ∧
    final.cpu = frameView start 9 ∧ final.memory = frameMemory start 9 := by
  obtain ⟨first, reserved, cpu, mem⟩ := reserveFrame entry
  have replay (left index : Nat) (endAt : index + left = 9) (cursor : Cursor start)
      (regs : cursor.cpu = frameView start index) (memory : cursor.memory = frameMemory start index) :
      ∃ final : Cursor start,
        Path start.place.code ((List.range' index left).map (frameSave start.place)) cursor.machine final.machine ∧
          final.cpu = frameView start 9 ∧ final.memory = frameMemory start 9 := by
    induction left generalizing index cursor with
    | zero =>
      have finished : index = 9 := by omega
      subst index
      exact ⟨cursor, .done _, regs, memory⟩
    | succ left ih =>
      obtain ⟨next, native, nextRegs, nextMemory⟩ := saveRegister entry cursor ⟨index, by omega⟩ regs memory
      obtain ⟨final, rest, finalRegs, finalMemory⟩ := ih (index + 1) (by omega) next nextRegs nextMemory
      rw [List.range'_succ, List.map_cons]
      exact ⟨final, .step native rest, finalRegs, finalMemory⟩
  obtain ⟨final, rest, regs, memory⟩ := replay 9 0 rfl first cpu mem
  unfold frameEvents
  rw [List.range_eq_range']
  exact ⟨final, .step reserved rest, regs, memory⟩

end Snappy.FrameUncompress.RISCV64
