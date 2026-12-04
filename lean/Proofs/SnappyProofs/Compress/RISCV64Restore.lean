import SnappyProofs.Compress.RISCV64Frame
import SnappyProofs.Compress.RISCV64Registers

noncomputable section

namespace Snappy.Compress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.ReadLength.RISCV64 (Event returnTarget_eq)
open Snappy.GetUncompressedLength.RISCV64 (retireStackAdjust stackAddress retireStackLoad)

theorem loadStackAt {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cursor : Cursor start)
    {site : Site} (located : siteAt site.1 = some site) (pc : cursor.cpu.pc = start.place.code + BitVec.ofNat 64 site.1)
    (slot : Fin 14) (dst : Reg) (sp : cursor.cpu.reg 2 = start.place.stack.base)
    (encoding : site.2.1.bytes.length = 2 ∧ site.2.2 = .C_LDSP (BitVec.ofNat 6 slot.val, .Regidx dst))
    :
    ∃ after : Cursor start, Encoder.Retirement wrapperImage start.place.code
        (Snappy.ReadLength.RISCV64.site start.place.code site.1 2 [⟨.read, start.place.stackAt (8 * slot.val), 8⟩])
        cursor.machine after.machine ∧
      after.cpu = (cursor.cpu.put dst (cursor.memory.read64 (start.place.stackAt (8 * slot.val)))).advance 2 ∧
      after.memory = cursor.memory := by
  obtain ⟨address, owned, alignment⟩ := frameAddress entry slot sp
  let seed := setNextPC cursor.machine (cursor.cpu.advance 2).pc
  have stable := cursor.system.trans (SystemRegistersAgree.setNextPC cursor.machine (cursor.cpu.advance 2).pc)
  have grant := entry.grants.read seed cursor.memory (start.place.stackAt (8 * slot.val)) 8 stable cursor.permissions
    (.inr (.inl owned)) (.inr ⟨.inr (.inr rfl), alignment⟩)
  rw [← address] at grant
  have ran := retireStackLoad cursor.machine cursor.cpu cursor.memory cursor.registers cursor.ram
    (BitVec.ofNat 6 slot.val) dst grant.bare ⟨grant.data, grant.physical, grant.ordinary, grant.accessible⟩
  have retire : RegisterRetires cursor.machine site.2.1.bytes.length site.2.2
      ((cursor.cpu.put dst (cursor.memory.read64 (stackAddress cursor.cpu (BitVec.ofNat 6 slot.val)))).advance 2) := by
    rw [encoding.1, encoding.2]
    exact ran
  obtain ⟨after, step, cpu, mem⟩ := advanceRegister entry cursor located pc retire
  have observedRead : observed cursor.cpu site = Snappy.ReadLength.RISCV64.site start.place.code site.1 2
      [⟨.read, start.place.stackAt (8 * slot.val), 8⟩] := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc, encoding.1, encoding.2]
    change _ ++ ([⟨.read, stackAddress cursor.cpu (BitVec.ofNat 6 slot.val), 8⟩] : Event) = _
    rw [address]
  exact ⟨after, observedRead ▸ step, by rwa [address] at cpu, mem⟩

@[simp] theorem registerAdvance (cpu : CPU) (size : Nat) (reg : Reg) :
    (cpu.advance size).reg reg = cpu.reg reg := rfl

def restoreIndex (i : Fin 9) : Site := (sites[i.val + 72]?).getD reserveSite

private theorem restoreIndexExact (i : Fin 9) :
    let site := restoreIndex i
    siteAt site.1 = some site ∧ site.1 = 196 + 2 * i.val ∧ site.2.1.bytes.length = 2 ∧
      site.2.2 = .C_LDSP (BitVec.ofNat 6 i.val, .Regidx preservedWords[i.val]!) := by
  have bound := i.isLt
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
      i.val = 6 ∨ i.val = 7 ∨ i.val = 8 := by omega
  dsimp only
  rcases cases with k | k | k | k | k | k | k | k | k <;>
    simp only [restoreIndex, k] <;> exact ⟨rfl, rfl, rfl, rfl⟩

def restoreEvent (p : Placement) (i : Nat) : Event :=
  Snappy.ReadLength.RISCV64.site p.code (196 + 2 * i) 2 [⟨.read, p.stackAt (8 * i), 8⟩]

def returnTrace (p : Placement) : List Event :=
  (List.range 9).map (restoreEvent p) ++
    [Snappy.ReadLength.RISCV64.site p.code 214 2, Snappy.ReadLength.RISCV64.site p.code 216 2]

private theorem savedRegNonzero (i : Fin 9) : preservedWords[i.val]! ≠ 0#5 :=
  (by decide +kernel : ∀ i : Fin 9, preservedWords[i.val]! ≠ 0#5) i

private theorem savedRegNotSP (i : Fin 9) : preservedWords[i.val]! ≠ 2#5 :=
  (by decide +kernel : ∀ i : Fin 9, preservedWords[i.val]! ≠ 2#5) i

theorem restoreSaved {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cursor : Cursor start) (i : Fin 9)
    (placed : cursor.cpu.pc = start.place.code + BitVec.ofNat 64 (196 + 2 * i.val))
    (sp : cursor.cpu.reg 2#5 = start.place.stack.base) (frame : FrameSaved start cursor.memory) :
    ∃ after : Cursor start, Encoder.Retirement wrapperImage start.place.code (restoreEvent start.place i.val)
        cursor.machine after.machine ∧ after.cpu.pc = start.place.code + BitVec.ofNat 64 (196 + 2 * (i.val + 1)) ∧
      (∀ r : Reg, after.cpu.reg r =
        if r = preservedWords[i.val]! then start.view.reg r else cursor.cpu.reg r) ∧ after.memory = cursor.memory := by
  let site := restoreIndex i
  obtain ⟨found, offset, width, instruction⟩ := restoreIndexExact i
  change siteAt site.1 = some site at found
  change site.1 = 196 + 2 * i.val at offset
  change site.2.1.bytes.length = 2 at width
  change site.2.2 = .C_LDSP (BitVec.ofNat 6 i.val, .Regidx preservedWords[i.val]!) at instruction
  have pc := placed.trans (congrArg (fun offset => start.place.code + BitVec.ofNat 64 offset) offset.symm)
  obtain ⟨after, step, shape, memory⟩ := loadStackAt entry cursor found pc
    ⟨i.val, by have := i.isLt; omega⟩ preservedWords[i.val]! sp ⟨width, instruction⟩
  refine ⟨after, by simpa only [restoreEvent, offset] using step, ?_, ?_, memory⟩
  · have next : 196 + 2 * i.val + 2 = 196 + 2 * (i.val + 1) := by omega
    simp only [shape, CPU.advance, pc_put, placed, BitVec.add_assoc, ← BitVec.ofNat_add, next]
  · intro r
    rw [shape, registerAdvance, reg_put, frame _ i.isLt]
    change (if r = 0#5 then 0#64 else if r = preservedWords[i.val]! then _ else _) = _
    by_cases zero : r = 0#5
    · subst r
      have apart : (0#5 : Reg) ≠ preservedWords[i.val]! := (savedRegNonzero i).symm
      rw [ite_eq_left rfl, ite_eq_right apart]
      exact (reg_zero cursor.cpu).symm
    · rw [ite_eq_right zero]
      by_cases same : r = preservedWords[i.val]!
      · subst r
        rw [ite_eq_left rfl]
      · exact (ite_eq_right same).trans (ite_eq_right same).symm

private theorem dropSaved (i : Fin 9) :
    preservedWords.drop i.val = preservedWords[i.val]! :: preservedWords.drop (i.val + 1) := by
  have bound := i.isLt
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
      i.val = 6 ∨ i.val = 7 ∨ i.val = 8 := by omega
  rcases cases with k | k | k | k | k | k | k | k | k <;> rw [k] <;> rfl

theorem restoreFrame {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (initial : Cursor start)
    (pc : initial.cpu.pc = start.place.code + 196#64)
    (sp : initial.cpu.reg 2#5 = start.place.stack.base) (frame : FrameSaved start initial.memory) :
    ∃ after : Cursor start,
      Encoder.Path wrapperImage start.place.code ((List.range 9).map (restoreEvent start.place)) initial.machine after.machine ∧
      after.cpu.pc = start.place.code + 214#64 ∧
      (∀ r : Reg, after.cpu.reg r = if r ∈ preservedWords then start.view.reg r else initial.cpu.reg r) ∧
      after.memory = initial.memory := by
  have replay (remaining pos : Nat) (endAt : pos + remaining = 9) (cursor : Cursor start)
      (atSite : cursor.cpu.pc = start.place.code + BitVec.ofNat 64 (196 + 2 * pos))
      (stack : cursor.cpu.reg 2#5 = start.place.stack.base) (saved : FrameSaved start cursor.memory) :
      ∃ after : Cursor start,
        Encoder.Path wrapperImage start.place.code ((List.range' pos remaining).map (restoreEvent start.place))
          cursor.machine after.machine ∧ after.cpu.pc = start.place.code + 214#64 ∧
        (∀ r : Reg, after.cpu.reg r = if r ∈ preservedWords.drop pos then start.view.reg r else cursor.cpu.reg r) ∧
        after.memory = cursor.memory := by
    induction remaining generalizing pos cursor with
    | zero =>
      have finalPos : pos = 9 := by omega
      subst pos
      exact ⟨cursor, .done _, atSite, fun r => (ite_eq_right (by change r ∉ []; simp)).symm, rfl⟩
    | succ remaining ih =>
      let i : Fin 9 := ⟨pos, by omega⟩
      obtain ⟨next, step, nextPC, register, memory⟩ := restoreSaved entry cursor i atSite stack saved
      have nextStack : next.cpu.reg 2#5 = start.place.stack.base := by
        rw [register, ite_eq_right (savedRegNotSP i).symm]
        exact stack
      obtain ⟨after, tail, finalPC, finalRegs, finalMem⟩ := ih (pos + 1) (by omega) next nextPC nextStack
        (memory.symm ▸ saved)
      refine ⟨after, Encoder.Path.next step tail, finalPC, ?_, finalMem.trans memory⟩
      intro r
      have rest := dropSaved i
      change preservedWords.drop pos = preservedWords[pos]! :: preservedWords.drop (pos + 1) at rest
      rw [finalRegs, rest]
      by_cases later : r ∈ preservedWords.drop (pos + 1)
      · have member := List.mem_cons_of_mem preservedWords[pos]! later
        rw [ite_eq_left later, ite_eq_left member]
      · rw [ite_eq_right later, register]
        by_cases same : r = preservedWords[pos]!
        · have member : r ∈ preservedWords[pos]! :: preservedWords.drop (pos + 1) := List.mem_cons.mpr (Or.inl same)
          rw [ite_eq_left same, ite_eq_left member]
        · have absent : r ∉ preservedWords[pos]! :: preservedWords.drop (pos + 1) :=
            fun found => (List.mem_cons.mp found).elim same later
          rw [ite_eq_right same, ite_eq_right absent]
  obtain ⟨after, path, finalPC, regs, mem⟩ := replay 9 0 rfl initial pc sp frame
  have same : List.range' 0 9 = List.range 9 := by decide +kernel
  exact ⟨after, same ▸ path, finalPC, regs, mem⟩

theorem returnToCaller {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cursor : Cursor start)
    (pc : cursor.cpu.pc = start.place.code + 214#64) (sp : cursor.cpu.reg 2#5 = start.place.stack.base)
    (ra : cursor.cpu.reg 1#5 = start.view.reg 1#5) :
    ∃ after : Cursor start, Encoder.Path wrapperImage start.place.code
      [Snappy.ReadLength.RISCV64.site start.place.code 214 2, Snappy.ReadLength.RISCV64.site start.place.code 216 2]
      cursor.machine after.machine ∧ after.cpu.pc = start.view.reg 1#5 ∧
      (∀ r : Reg, after.cpu.reg r = if r = 2#5 then start.view.reg 2#5 else cursor.cpu.reg r) ∧
      after.memory = cursor.memory := by
  let release := reviewed 214
  have ran := retireStackAdjust cursor.machine cursor.cpu cursor.registers 7
  obtain ⟨released, step, releaseCPU, releaseMemory⟩ := advanceRegister entry cursor (site := release) rfl pc ran
  have releaseEvent : observed cursor.cpu release = Snappy.ReadLength.RISCV64.site start.place.code 214 2 := by
    change Snappy.ReadLength.RISCV64.instructionFetch cursor.cpu.pc 2 ++ [] = _
    rw [pc]
    rfl
  have stackTop : cursor.cpu.reg 2#5 + (((7 : BitVec 6) ++ 0#4).signExtend 12).signExtend 64 = start.view.reg 2#5 := by
    rw [sp, show start.view.reg 2#5 = _ from entry.stackTop]
    rfl
  have releaseReg (r : Reg) : released.cpu.reg r =
      if r = 2#5 then start.view.reg 2#5 else cursor.cpu.reg r := by
    rw [releaseCPU, registerAdvance, reg_put]
    change (if r = 0#5 then 0#64 else if r = 2#5 then
      cursor.cpu.reg 2#5 + (((7 : BitVec 6) ++ 0#4).signExtend 12).signExtend 64 else cursor.cpu.reg r) = _
    rw [stackTop]
    by_cases zero : r = 0#5
    · subst r
      rw [ite_eq_left rfl, ite_eq_right (by decide : (0#5 : Reg) ≠ 2#5)]
      exact (reg_zero cursor.cpu).symm
    · rw [ite_eq_right zero]
  have jumpPC : released.cpu.pc = start.place.code + 216#64 := by
    simp [releaseCPU, CPU.advance, pc_put, pc, BitVec.add_assoc]
  have jumpTarget : released.cpu.reg 1#5 = start.view.reg 1#5 := by
    have kept := releaseReg 1#5
    rw [ite_eq_right (by decide : (1#5 : Reg) ≠ 2#5)] at kept
    exact kept.trans ra
  have aligned : (released.cpu.reg 1#5).toNat % 2 = 0 := by rw [jumpTarget]; exact entry.continuation.1
  have target := (returnTarget_eq released.cpu aligned).trans jumpTarget
  let jump := reviewed 216
  have profile := cursorProfile entry released
  have jumped := retire_C_JR released.machine released.cpu released.registers 1 _ profile.misaValue
    (by decide +kernel) profile.privilege profile.security
  change RegisterRetires released.machine 2 (.C_JR (.Regidx 1))
    { released.cpu with pc := Snappy.ReadLength.RISCV64.returnTarget released.cpu } at jumped
  rw [target] at jumped
  obtain ⟨after, ret, finalCPU, finalMem⟩ := advanceRegister entry released (site := jump) rfl jumpPC jumped
  have jumpEvent : observed released.cpu jump = Snappy.ReadLength.RISCV64.site start.place.code 216 2 := by
    change Snappy.ReadLength.RISCV64.instructionFetch released.cpu.pc 2 ++ [] = _
    rw [jumpPC]
    rfl
  exact ⟨after, Encoder.Path.next (releaseEvent ▸ step) (Encoder.Path.next (jumpEvent ▸ ret) (.done _)),
    congrArg CPU.pc finalCPU, fun r => (congrArg (fun v : CPU => v.reg r) finalCPU).trans (releaseReg r),
    finalMem.trans releaseMemory⟩

end Snappy.Compress.RISCV64
