import SnappyProofs.CompressBlock.RISCV64Prologue
import SnappyProofs.CompressBlock.RISCV64Transfers
import SnappyProofs.RISCV64Control

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site LoadGrant)
open Snappy.ReadLength.RISCV64 (Event returnTarget_eq)
open Snappy.GetUncompressedLength.RISCV64 (retireStackAdjust retireStackLoad stackAddress)
open Snappy.Compress.RISCV64.Encoder

set_option maxRecDepth 65536

private theorem registerAdvance (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl

def FrameSaved (start : Call) (memory : Memory) : Prop :=
  ∀ i < 11, memory.read64 (frameAddress start i) = start.view.reg savedRegisters[i]!

private theorem loadStackAt {start : Call} (entry : Entry image start) (c : Cursor start)
    {site : Site} (found : siteAt site.offset = some site)
    (pc : c.cpu.pc = start.code + BitVec.ofNat 64 site.offset)
    (slot : Fin 12) (dst : Reg) (sp : c.cpu.reg 2 = start.stackRegion.base)
    (encoding : site.encoding.bytes.length = 2 ∧
      site.instruction = .C_LDSP (BitVec.ofNat 6 slot.val, .Regidx dst)) :
    ∃ after : Cursor start, Retirement image start.code (observed c.cpu site) c.machine after.machine ∧
      after.cpu = (c.cpu.put dst (c.memory.read64 (frameAddress start slot.val))).advance 2 ∧
      after.memory = c.memory := by
  obtain ⟨address, inside, aligned⟩ := frameIn entry slot sp
  have scope : DataScoped start c.cpu site := by
    apply scopeDataRead (address := frameAddress start slot.val) (width := 8) _ (.inr (.inr inside))
    rw [encoding.2]
    change ([⟨.read, stackAddress c.cpu (BitVec.ofNat 6 slot.val), 8⟩] : Event) = _
    rw [address]
  apply c.regStep entry found pc (scope := scope)
  rw [encoding.1, encoding.2]
  let seed := setNextPC c.machine (c.cpu.advance 2).pc
  have stable := c.system.trans (SystemRegistersAgree.setNextPC c.machine (c.cpu.advance 2).pc)
  have grant := entry.grants.read seed c.memory (frameAddress start slot.val) 8 stable c.permissions
    (.inr (.inr inside)) (.inr ⟨.inr (.inr rfl), aligned⟩)
  rw [← address] at grant
  have physical : LoadGrant seed c.memory (stackAddress c.cpu (BitVec.ofNat 6 slot.val)) 8 :=
    ⟨grant.data, grant.physical, grant.ordinary, grant.accessible⟩
  rw [← address]
  exact retireStackLoad c.machine c.cpu c.memory c.registers c.ram (BitVec.ofNat 6 slot.val) dst grant.bare physical

def restoreIndex (i : Fin 11) : Site := (sites[i.val + 316]?).getD reserveSite

private theorem restoreIndexExact (i : Fin 11) :
    let site := restoreIndex i
    siteAt site.1 = some site ∧ site.1 = 1030 + 2 * i.val ∧ site.2.1.bytes.length = 2 ∧
      site.2.2 = .C_LDSP (BitVec.ofNat 6 i.val, .Regidx savedRegisters[i.val]!) := by
  have bound := i.isLt
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
      i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 := by omega
  dsimp only
  rcases cases with k | k | k | k | k | k | k | k | k | k | k <;>
    simp only [restoreIndex, k] <;> exact ⟨rfl, rfl, rfl, rfl⟩

def restoreEvent (start : Call) (i : Nat) : Event :=
  Snappy.ReadLength.RISCV64.site start.code (1030 + 2 * i) 2 [⟨.read, frameAddress start i, 8⟩]

private theorem savedRegNonzero (i : Fin 11) : savedRegisters[i.val]! ≠ 0#5 :=
  (by decide +kernel : ∀ i : Fin 11, savedRegisters[i.val]! ≠ 0#5) i

private theorem savedRegNotSP (i : Fin 11) : savedRegisters[i.val]! ≠ 2#5 :=
  (by decide +kernel : ∀ i : Fin 11, savedRegisters[i.val]! ≠ 2#5) i

theorem restoreSaved {start : Call} (entry : Entry image start) (cursor : Cursor start) (i : Fin 11)
    (placed : cursor.cpu.pc = start.code + BitVec.ofNat 64 (1030 + 2 * i.val))
    (sp : cursor.cpu.reg 2#5 = start.stackRegion.base) (frame : FrameSaved start cursor.memory) :
    ∃ after : Cursor start, Retirement image start.code (restoreEvent start i.val)
        cursor.machine after.machine ∧ after.cpu.pc = start.code + BitVec.ofNat 64 (1030 + 2 * (i.val + 1)) ∧
      (∀ r : Reg, after.cpu.reg r =
        if r = savedRegisters[i.val]! then start.view.reg r else cursor.cpu.reg r) ∧ after.memory = cursor.memory := by
  let site := restoreIndex i
  obtain ⟨found, offset, width, instruction⟩ := restoreIndexExact i
  change siteAt site.1 = some site at found
  change site.1 = 1030 + 2 * i.val at offset
  change site.2.1.bytes.length = 2 at width
  change site.instruction = .C_LDSP (BitVec.ofNat 6 i.val, .Regidx savedRegisters[i.val]!) at instruction
  have pc := placed.trans (congrArg (fun offset => start.code + BitVec.ofNat 64 offset) offset.symm)
  obtain ⟨after, step, shape, memory⟩ := loadStackAt entry cursor found pc
    ⟨i.val, by have := i.isLt; omega⟩ savedRegisters[i.val]! sp ⟨width, instruction⟩

  have ⟨address, _, _⟩ := frameIn entry (⟨i.val, by have := i.isLt; omega⟩ : Fin 12) sp
  have event : observed cursor.cpu site = restoreEvent start i.val := by
    unfold observed restoreEvent Snappy.ReadLength.RISCV64.site
    rw [pc, offset, width, instruction]
    change _ ++ ([⟨.read, stackAddress cursor.cpu (BitVec.ofNat 6 i.val), 8⟩] : Event) = _
    rw [address]
  refine ⟨after, event ▸ step, ?_, ?_, memory⟩
  · have next : 1030 + 2 * i.val + 2 = 1030 + 2 * (i.val + 1) := by omega
    simp only [shape, CPU.advance, pc_put, placed, BitVec.add_assoc, ← BitVec.ofNat_add, next]
  · intro r
    rw [shape, registerAdvance, reg_put, frame _ i.isLt]
    change (if r = 0#5 then 0#64 else if r = savedRegisters[i.val]! then _ else _) = _
    by_cases zero : r = 0#5
    · subst r
      have apart : (0#5 : Reg) ≠ savedRegisters[i.val]! := (savedRegNonzero i).symm
      rw [ite_eq_left rfl, ite_eq_right apart]
      exact (reg_zero cursor.cpu).symm
    · rw [ite_eq_right zero]
      by_cases same : r = savedRegisters[i.val]!
      · subst r
        rw [ite_eq_left rfl]
      · exact (ite_eq_right same).trans (ite_eq_right same).symm

private theorem dropSaved (i : Fin 11) :
    savedRegisters.drop i.val = savedRegisters[i.val]! :: savedRegisters.drop (i.val + 1) := by
  have bound := i.isLt
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
      i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 := by omega
  rcases cases with k | k | k | k | k | k | k | k | k | k | k <;> rw [k] <;> rfl

theorem restoreFrame {start : Call} (entry : Entry image start) (initial : Cursor start)
    (pc : initial.cpu.pc = start.code + 1030#64)
    (sp : initial.cpu.reg 2#5 = start.stackRegion.base) (frame : FrameSaved start initial.memory) :
    ∃ after : Cursor start,
      Path image start.code ((List.range 11).map (restoreEvent start)) initial.machine after.machine ∧
      after.cpu.pc = start.code + 1052#64 ∧
      (∀ r : Reg, after.cpu.reg r = if r ∈ savedRegisters then start.view.reg r else initial.cpu.reg r) ∧
      after.memory = initial.memory := by
  have replay (remaining pos : Nat) (endAt : pos + remaining = 11) (cursor : Cursor start)
      (atSite : cursor.cpu.pc = start.code + BitVec.ofNat 64 (1030 + 2 * pos))
      (stack : cursor.cpu.reg 2#5 = start.stackRegion.base) (saved : FrameSaved start cursor.memory) :
      ∃ after : Cursor start,
        Path image start.code ((List.range' pos remaining).map (restoreEvent start))
          cursor.machine after.machine ∧ after.cpu.pc = start.code + 1052#64 ∧
        (∀ r : Reg, after.cpu.reg r = if r ∈ savedRegisters.drop pos then start.view.reg r else cursor.cpu.reg r) ∧
        after.memory = cursor.memory := by
    induction remaining generalizing pos cursor with
    | zero =>
      have finalPos : pos = 11 := by omega
      subst pos
      exact ⟨cursor, Path.done _, atSite, fun r => (ite_eq_right (by change r ∉ []; simp)).symm, rfl⟩
    | succ remaining ih =>
      let i : Fin 11 := ⟨pos, by omega⟩
      obtain ⟨next, step, nextPC, register, memory⟩ := restoreSaved entry cursor i atSite stack saved
      have nextStack : next.cpu.reg 2#5 = start.stackRegion.base := by
        rw [register, ite_eq_right (savedRegNotSP i).symm]
        exact stack
      obtain ⟨after, tail, finalPC, finalRegs, finalMem⟩ := ih (pos + 1) (by omega) next nextPC nextStack
        (memory.symm ▸ saved)
      refine ⟨after, Path.next step tail, finalPC, ?_, finalMem.trans memory⟩
      intro r
      have rest := dropSaved i
      change savedRegisters.drop pos = savedRegisters[pos]! :: savedRegisters.drop (pos + 1) at rest
      rw [finalRegs, rest]
      by_cases later : r ∈ savedRegisters.drop (pos + 1)
      · have member := List.mem_cons_of_mem savedRegisters[pos]! later
        rw [ite_eq_left later, ite_eq_left member]
      · rw [ite_eq_right later, register]
        by_cases same : r = savedRegisters[pos]!
        · have member : r ∈ savedRegisters[pos]! :: savedRegisters.drop (pos + 1) := List.mem_cons.mpr (Or.inl same)
          rw [ite_eq_left same, ite_eq_left member]
        · have absent : r ∉ savedRegisters[pos]! :: savedRegisters.drop (pos + 1) :=
            fun found => (List.mem_cons.mp found).elim same later
          rw [ite_eq_right same, ite_eq_right absent]
  obtain ⟨after, path, finalPC, regs, mem⟩ := replay 11 0 rfl initial pc sp frame
  have same : List.range' 0 11 = List.range 11 := by decide +kernel
  exact ⟨after, same ▸ path, finalPC, regs, mem⟩

theorem returnToCaller {start : Call} (entry : Entry image start) (cursor : Cursor start)
    (pc : cursor.cpu.pc = start.code + 1052#64) (sp : cursor.cpu.reg 2#5 = start.stackRegion.base)
    (ra : cursor.cpu.reg 1#5 = start.view.reg 1#5) :
    ∃ after : Cursor start, Path image start.code
      [Snappy.ReadLength.RISCV64.site start.code 1052 2, Snappy.ReadLength.RISCV64.site start.code 1054 2]
      cursor.machine after.machine ∧ after.cpu.pc = start.view.reg 1#5 ∧
      (∀ r : Reg, after.cpu.reg r = if r = 2#5 then start.view.reg 2#5 else cursor.cpu.reg r) ∧
      after.memory = cursor.memory := by
  let release : Site := ⟨1052, .compressed 0x6125, .C_ADDI16SP 6⟩
  have ran := retireStackAdjust cursor.machine cursor.cpu cursor.registers 6
  obtain ⟨released, step, releaseCPU, releaseMemory⟩ := cursor.regStep entry (site := release) rfl pc ran
  have releaseEvent : observed cursor.cpu release = Snappy.ReadLength.RISCV64.site start.code 1052 2 := by
    change Snappy.ReadLength.RISCV64.instructionFetch cursor.cpu.pc 2 ++ [] = _
    rw [pc]
    rfl
  have stackTop : cursor.cpu.reg 2#5 + (((6 : BitVec 6) ++ 0#4).signExtend 12).signExtend 64 = start.view.reg 2#5 := by
    rw [sp]
    change start.view.reg 2 - 96#64 + _ = _
    have positive : (((6 : BitVec 6) ++ 0#4).signExtend 12).signExtend 64 = 96#64 := by decide +kernel
    rw [positive]
    bv_omega
  have releaseReg (r : Reg) : released.cpu.reg r =
      if r = 2#5 then start.view.reg 2#5 else cursor.cpu.reg r := by
    rw [releaseCPU, registerAdvance, reg_put]
    change (if r = 0#5 then 0#64 else if r = 2#5 then
      cursor.cpu.reg 2#5 + (((6 : BitVec 6) ++ 0#4).signExtend 12).signExtend 64 else cursor.cpu.reg r) = _
    rw [stackTop]
    by_cases zero : r = 0#5
    · subst r
      rw [ite_eq_left rfl, ite_eq_right (by decide : (0#5 : Reg) ≠ 2#5)]
      exact (reg_zero cursor.cpu).symm
    · rw [ite_eq_right zero]
  have jumpPC : released.cpu.pc = start.code + 1054#64 := by
    simp [releaseCPU, CPU.advance, pc_put, pc, BitVec.add_assoc]
  have jumpTarget : released.cpu.reg 1#5 = start.view.reg 1#5 := by
    have kept := releaseReg 1#5
    rw [ite_eq_right (by decide : (1#5 : Reg) ≠ 2#5)] at kept
    exact kept.trans ra
  have aligned : (released.cpu.reg 1#5).toNat % 2 = 0 := by rw [jumpTarget]; exact entry.linkAligned
  have target := (returnTarget_eq released.cpu aligned).trans jumpTarget
  let jump : Site := ⟨1054, .compressed 0x8082, .C_JR (.Regidx 1)⟩
  have profile := released.profile entry
  have jumped := retire_C_JR released.machine released.cpu released.registers 1 _ profile.misaValue
    (by decide +kernel) profile.privilege profile.security
  change RegisterRetires released.machine 2 (.C_JR (.Regidx 1))
    { released.cpu with pc := Snappy.ReadLength.RISCV64.returnTarget released.cpu } at jumped
  rw [target] at jumped
  obtain ⟨after, ret, finalCPU, finalMem⟩ := released.regStep entry (site := jump) rfl jumpPC jumped
  have jumpEvent : observed released.cpu jump = Snappy.ReadLength.RISCV64.site start.code 1054 2 := by
    change Snappy.ReadLength.RISCV64.instructionFetch released.cpu.pc 2 ++ [] = _
    rw [jumpPC]
    rfl
  exact ⟨after, Path.next (releaseEvent ▸ step) (Path.next (jumpEvent ▸ ret) (Path.done _)),
    congrArg CPU.pc finalCPU, fun r => (congrArg (fun v : CPU => v.reg r) finalCPU).trans (releaseReg r),
    finalMem.trans releaseMemory⟩

end Snappy.CompressBlock.RISCV64
