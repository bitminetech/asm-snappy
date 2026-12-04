import SnappyProofs.Uncompress.RISCV64Guard

noncomputable section

namespace Snappy.Uncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.GetUncompressedLength.RISCV64 (retireAdd stackAddress)
open Snappy.ReadLength.RISCV64 (Event)

def packSourceTrace (p : Placement) : List Event :=
  [Snappy.ReadLength.RISCV64.site p.code 68 2 [⟨.read, p.stackAt 80, 8⟩],
   Snappy.ReadLength.RISCV64.site p.code 70 2,
   Snappy.ReadLength.RISCV64.site p.code 72 2 [⟨.write, p.stackAt 80, 8⟩],
   Snappy.ReadLength.RISCV64.site p.code 74 2 [⟨.read, p.stackAt 88, 8⟩],
   Snappy.ReadLength.RISCV64.site p.code 76 4,
   Snappy.ReadLength.RISCV64.site p.code 80 2 [⟨.write, p.stackAt 88, 8⟩]]

def sourceMemory (p : Placement) (cpu : CPU) (memory : Memory) : Memory :=
  let consumed := cpu.reg 28
  let ptr := memory.read64 (p.stackAt 80) + consumed
  let bytes := memory.read64 (p.stackAt 88) - consumed
  (memory.write64 (p.stackAt 80) ptr).write64 (p.stackAt 88) bytes

private theorem sourceWordsAfterFirst (p : Placement) (memory : Memory) (value : Addr) :
    (memory.write64 (p.stackAt 80) value).read64 (p.stackAt 88) = memory.read64 (p.stackAt 88) :=
  stackSlotRead p memory 11 10 value (by decide) (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
theorem packSource {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (pc : cursor.cpu.pc = start.place.code + 68#64) (sp : cursor.cpu.reg 2#5 = start.place.stack.base) :
    ∃ after : Cursor start, Path start.place.code (packSourceTrace start.place) cursor.machine after.machine ∧
      after.cpu.pc = start.place.code + 82#64 ∧
      (∀ r : Reg, r ≠ 5#5 → after.cpu.reg r = cursor.cpu.reg r) ∧
      after.memory = sourceMemory start.place cursor.cpu cursor.memory := by
  obtain ⟨pointer, step68, c68, m68⟩ := loadStackAt entry cursor (site := reviewed 68) rfl pc
    ⟨10, by decide⟩ 5 sp ⟨rfl, rfl⟩ (by decide)
  have pc70 : pointer.cpu.pc = start.place.code + 70#64 := by
    simp [c68, CPU.advance, pc_put, pc, BitVec.add_assoc]
  obtain ⟨advanced, step70, c70, m70⟩ := advanceRegister entry pointer (site := reviewed 70) rfl pc70
    (retireAdd pointer.machine pointer.cpu pointer.registers 5 28) (keepsWrite pointer.cpu 5 _ (by decide))
  have pc72 : advanced.cpu.pc = start.place.code + 72#64 := by
    simp [c70, CPU.advance, pc_put, pc70, BitVec.add_assoc]
  have sp72 : advanced.cpu.reg 2#5 = start.place.stack.base := by simp [c70, c68, reg_put, sp]
  obtain ⟨a80, inside80, align80⟩ := frameAddress entry ⟨10, by decide⟩ sp72
  change stackAddress advanced.cpu 10 = start.place.stackAt 80 at a80
  obtain ⟨stored, step72, c72, m72⟩ := storeStackAt entry advanced (site := reviewed 72) rfl pc72 10 5
    ⟨rfl, rfl⟩ (a80.symm ▸ inside80) (a80.symm ▸ align80)
  have pc74 : stored.cpu.pc = start.place.code + 74#64 := by
    simp [c72, CPU.advance, pc72, BitVec.add_assoc]
  have sp74 : stored.cpu.reg 2#5 = start.place.stack.base := by simp [c72, sp72]
  obtain ⟨count, step74, c74, m74⟩ := loadStackAt entry stored (site := reviewed 74) rfl pc74
    ⟨11, by decide⟩ 5 sp74 ⟨rfl, rfl⟩ (by decide)
  have pc76 : count.cpu.pc = start.place.code + 76#64 := by
    simp [c74, CPU.advance, pc_put, pc74, BitVec.add_assoc]
  obtain ⟨reduced, step76, c76, m76⟩ := advanceRegister entry count (site := reviewed 76) rfl pc76
    (retireSub count.machine count.cpu count.registers 5 5 28) (keepsWrite count.cpu 5 _ (by decide))
  have pc80 : reduced.cpu.pc = start.place.code + 80#64 := by
    simp [c76, CPU.advance, pc_put, pc76, BitVec.add_assoc]
  have sp80 : reduced.cpu.reg 2#5 = start.place.stack.base := by simp [c76, c74, reg_put, sp74]
  obtain ⟨a88, inside88, align88⟩ := frameAddress entry ⟨11, by decide⟩ sp80
  change stackAddress reduced.cpu 11 = start.place.stackAt 88 at a88
  obtain ⟨after, step80, c80, m80⟩ := storeStackAt entry reduced (site := reviewed 80) rfl pc80 11 5
    ⟨rfl, rfl⟩ (a88.symm ▸ inside88) (a88.symm ▸ align88)
  have e70 : observed pointer.cpu (reviewed 70) = Snappy.ReadLength.RISCV64.site start.place.code 70 2 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc70]
    rfl
  have e72 : observed advanced.cpu (reviewed 72) = Snappy.ReadLength.RISCV64.site start.place.code 72 2
      [⟨.write, start.place.stackAt 80, 8⟩] := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc72]
    change _ ++ ([⟨.write, stackAddress advanced.cpu 10, 8⟩] : Event) = _
    rw [a80]
    rfl
  have e76 : observed count.cpu (reviewed 76) = Snappy.ReadLength.RISCV64.site start.place.code 76 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc76]
    rfl
  have e80 : observed reduced.cpu (reviewed 80) = Snappy.ReadLength.RISCV64.site start.place.code 80 2
      [⟨.write, start.place.stackAt 88, 8⟩] := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc80]
    change _ ++ ([⟨.write, stackAddress reduced.cpu 11, 8⟩] : Event) = _
    rw [a88]
    rfl
  have finishPC : after.cpu.pc = start.place.code + 82#64 := by
    simp [c80, CPU.advance, pc80, BitVec.add_assoc]
  have p80 : advanced.cpu.reg 5#5 = cursor.memory.read64 (start.place.stackAt 80) + cursor.cpu.reg 28#5 := by
    simp [c70, c68, reg_put]
  have consumed74 : count.cpu.reg 28#5 = cursor.cpu.reg 28#5 := by
    simp [c74, c72, c70, c68, reg_put]
  have count74 : count.cpu.reg 5#5 = cursor.memory.read64 (start.place.stackAt 88) := by
    rw [c74]
    simp [reg_put]
    rw [m72, a80, m70, m68]
    exact sourceWordsAfterFirst _ _ _
  have value : reduced.cpu.reg 5#5 = cursor.memory.read64 (start.place.stackAt 88) - cursor.cpu.reg 28#5 := by
    rw [c76]
    change ((count.cpu.put 5 (count.cpu.reg 5#5 - count.cpu.reg 28#5)).advance 4).reg 5#5 = _
    simp [reg_put, count74, consumed74]
  refine ⟨after, .cons step68 (.cons (e70 ▸ step70) (.cons (e72 ▸ step72)
    (.cons step74 (.cons (e76 ▸ step76) (.cons (e80 ▸ step80) (.empty _ _)))))), finishPC, ?_, ?_⟩
  · intro r saved
    by_cases zero : r = 0#5
    · subst r
      exact (reg_zero _).trans (reg_zero _).symm
    · rw [c80, c76, c74, c72, c70, c68]
      simp only [registerAdvance]
      have z : r ≠ (0 : Reg) := zero
      have other : r ≠ (5 : Reg) := saved
      rw [reg_put, ite_eq_right z, ite_eq_right other, registerAdvance, reg_put, ite_eq_right z,
        ite_eq_right other, registerAdvance, registerAdvance, reg_put, ite_eq_right z, ite_eq_right other,
        registerAdvance, reg_put, ite_eq_right z, ite_eq_right other]
  · rw [m80, a88, (show reduced.cpu.reg 5 = _ from value), m76, m74, m72, a80,
      (show advanced.cpu.reg 5 = _ from p80), m70, m68]
    rfl

end Snappy.Uncompress.RISCV64
