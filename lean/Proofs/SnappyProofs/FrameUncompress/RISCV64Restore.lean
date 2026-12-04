import SnappyProofs.FrameUncompress.RISCV64StackRows
import SnappyProofs.FrameUncompress.RISCV64Prologue

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event returnTarget_eq)
open Snappy.GetUncompressedLength.RISCV64 (retireStackAdjust)

@[simp] theorem registerAdvance (cpu : CPU) (size : Nat) (reg : Reg) :
    (cpu.advance size).reg reg = cpu.reg reg := rfl

private theorem restoreRow (i : Fin 9) :
    AtRow (476 + 2 * i.val) 2 (.C_LDSP (BitVec.ofNat 6 i.val, .Regidx preservedWords[i.val]!)) := by
  have bound := i.isLt
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨
      i.val = 7 ∨ i.val = 8 := by omega
  rcases cases with k | k | k | k | k | k | k | k | k <;> rw [k] <;> exact ⟨rfl, rfl, rfl, rfl⟩

def FrameSaved (start : Invocation) (memory : Memory) : Prop :=
  ∀ i : Nat, i < 9 → memory.read64 (start.place.stack + BitVec.ofNat 64 (8 * i)) = start.view.reg preservedWords[i]!

def restoreEvent (p : Placement) (i : Nat) : Event :=
  Snappy.ReadLength.RISCV64.site p.code (476 + 2 * i) 2 [⟨.read, p.stack + BitVec.ofNat 64 (8 * i), 8⟩]

def returnTrace (p : Placement) : List Event :=
  (List.range 9).map (restoreEvent p) ++
    [Snappy.ReadLength.RISCV64.site p.code 494 2, Snappy.ReadLength.RISCV64.site p.code 496 2]

private theorem savedRegNonzero (i : Fin 9) : preservedWords[i.val]! ≠ 0#5 :=
  (by decide +kernel : ∀ i : Fin 9, preservedWords[i.val]! ≠ 0#5) i

private theorem savedRegNotSP (i : Fin 9) : preservedWords[i.val]! ≠ 2#5 :=
  (by decide +kernel : ∀ i : Fin 9, preservedWords[i.val]! ≠ 2#5) i

theorem restoreSaved {start : Invocation} (entry : Entry start) (cursor : Cursor start) (i : Fin 9)
    (placed : cursor.cpu.pc = start.place.code + BitVec.ofNat 64 (476 + 2 * i.val))
    (sp : cursor.cpu.reg 2#5 = start.place.stack) (frame : FrameSaved start cursor.memory) :
    ∃ after : Cursor start, Retires start.place.code (restoreEvent start.place i.val)
        cursor.machine after.machine ∧ after.cpu.pc = start.place.code + BitVec.ofNat 64 (476 + 2 * (i.val + 1)) ∧
      (∀ r : Reg, after.cpu.reg r =
        if r = preservedWords[i.val]! then start.view.reg r else cursor.cpu.reg r) ∧ after.memory = cursor.memory := by
  let slot : Fin 16 := ⟨i.val, by have := i.isLt; omega⟩
  obtain ⟨after, step, shape, memory⟩ := loadStackRow entry cursor slot preservedWords[i.val]! (restoreRow i) placed sp
  refine ⟨after, step, ?_, ?_, memory⟩
  · have next : 476 + 2 * i.val + 2 = 476 + 2 * (i.val + 1) := by omega
    simp only [shape, CPU.advance, pc_put, placed, BitVec.add_assoc, ← BitVec.ofNat_add, next]
  · intro r
    rw [shape, registerAdvance, reg_put]
    change (if r = 0#5 then 0#64 else if r = preservedWords[i.val]! then
      cursor.memory.read64 (start.place.stack + BitVec.ofNat 64 (8 * i.val)) else _) = _
    rw [frame _ i.isLt]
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

theorem restoreFrame {start : Invocation} (entry : Entry start) (initial : Cursor start)
    (pc : initial.cpu.pc = start.place.code + 476#64)
    (sp : initial.cpu.reg 2#5 = start.place.stack) (frame : FrameSaved start initial.memory) :
    ∃ after : Cursor start,
      Path start.place.code ((List.range 9).map (restoreEvent start.place)) initial.machine after.machine ∧
      after.cpu.pc = start.place.code + 494#64 ∧
      (∀ r : Reg, after.cpu.reg r = if r ∈ preservedWords then start.view.reg r else initial.cpu.reg r) ∧
      after.memory = initial.memory := by
  have replay (remaining pos : Nat) (endAt : pos + remaining = 9) (cursor : Cursor start)
      (atSite : cursor.cpu.pc = start.place.code + BitVec.ofNat 64 (476 + 2 * pos))
      (stack : cursor.cpu.reg 2#5 = start.place.stack) (saved : FrameSaved start cursor.memory) :
      ∃ after : Cursor start,
        Path start.place.code ((List.range' pos remaining).map (restoreEvent start.place))
          cursor.machine after.machine ∧ after.cpu.pc = start.place.code + 494#64 ∧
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
      have nextStack : next.cpu.reg 2#5 = start.place.stack := by
        rw [register, ite_eq_right (savedRegNotSP i).symm]
        exact stack
      obtain ⟨after, tail, finalPC, finalRegs, finalMem⟩ := ih (pos + 1) (by omega) next nextPC nextStack
        (memory.symm ▸ saved)
      refine ⟨after, Path.step step tail, finalPC, ?_, finalMem.trans memory⟩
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

theorem returnToCaller {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (pc : cursor.cpu.pc = start.place.code + 494#64) (sp : cursor.cpu.reg 2#5 = start.place.stack)
    (ra : cursor.cpu.reg 1#5 = start.view.reg 1#5) :
    ∃ after : Cursor start, Path start.place.code
      [Snappy.ReadLength.RISCV64.site start.place.code 494 2, Snappy.ReadLength.RISCV64.site start.place.code 496 2]
      cursor.machine after.machine ∧ after.cpu.pc = start.view.reg 1#5 ∧
      (∀ r : Reg, after.cpu.reg r = if r = 2#5 then start.view.reg 2#5 else cursor.cpu.reg r) ∧
      after.memory = cursor.memory := by
  obtain ⟨m, ran, regs, ram, system⟩ := retireStackAdjust cursor.machine cursor.cpu cursor.registers 8
  let release : AtRow 494 2 (.C_ADDI16SP 8) := ⟨rfl, rfl, rfl, rfl⟩
  have result : RegisterRetires cursor.machine 2 (.C_ADDI16SP 8) _ := ⟨m, ran, regs, ram, system⟩
  obtain ⟨released, step, releaseCPU, releaseMemory⟩ := registerRow entry cursor release pc result rfl
  have stackTop : cursor.cpu.reg 2#5 + (((8 : BitVec 6) ++ 0#4).signExtend 12).signExtend 64 = start.view.reg 2#5 := by
    rw [sp, show start.view.reg 2#5 = _ from entry.stackArg]
    rfl
  have releaseReg (r : Reg) : released.cpu.reg r =
      if r = 2#5 then start.view.reg 2#5 else cursor.cpu.reg r := by
    rw [releaseCPU, registerAdvance, reg_put]
    change (if r = 0#5 then 0#64 else if r = 2#5 then
      cursor.cpu.reg 2#5 + (((8 : BitVec 6) ++ 0#4).signExtend 12).signExtend 64 else cursor.cpu.reg r) = _
    rw [stackTop]
    by_cases zero : r = 0#5
    · subst r
      rw [ite_eq_left rfl, ite_eq_right (by decide : (0#5 : Reg) ≠ 2#5)]
      exact (reg_zero cursor.cpu).symm
    · rw [ite_eq_right zero]
  have jumpPC : released.cpu.pc = start.place.code + 496#64 := by
    simp [releaseCPU, CPU.advance, pc_put, pc, BitVec.add_assoc]
  have jumpTarget : released.cpu.reg 1#5 = start.view.reg 1#5 := by
    have kept := releaseReg 1#5
    rw [ite_eq_right (by decide : (1#5 : Reg) ≠ 2#5)] at kept
    exact kept.trans ra
  have aligned : (released.cpu.reg 1#5).toNat % 2 = 0 := by
    rw [jumpTarget]
    have low := entry.linkAlign
    change (start.view.reg 1#5).getLsbD 0 = false at low
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at low
    omega
  have target := (returnTarget_eq released.cpu aligned).trans jumpTarget
  let jump : AtRow 496 2 (.C_JR (.Regidx 1)) := ⟨rfl, rfl, rfl, rfl⟩
  have profile := released.profile entry
  have jumped := retire_C_JR released.machine released.cpu released.registers 1 _ profile.misaValue
    (by decide +kernel) profile.privilege profile.security
  change RegisterRetires released.machine 2 (.C_JR (.Regidx 1))
    { released.cpu with pc := Snappy.ReadLength.RISCV64.returnTarget released.cpu } at jumped
  rw [target] at jumped
  obtain ⟨after, ret, finalCPU, finalMem⟩ := registerRow entry released jump jumpPC jumped rfl
  exact ⟨after, Path.step step (Path.step ret (.done _)),
    congrArg CPU.pc finalCPU, fun r => (congrArg (fun v : CPU => v.reg r) finalCPU).trans (releaseReg r),
    finalMem.trans releaseMemory⟩

end Snappy.FrameUncompress.RISCV64
