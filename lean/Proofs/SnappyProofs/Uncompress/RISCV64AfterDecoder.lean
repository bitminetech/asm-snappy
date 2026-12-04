import SnappyProofs.Uncompress.RISCV64DecoderReturn
import SnappyProofs.Uncompress.RISCV64Guard
import SnappyProofs.Uncompress.RISCV64Restore

noncomputable section

namespace Snappy.Uncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.GetUncompressedLength.RISCV64 (containsSubregion)

private theorem noData {p : Placement} {curr : CPU} {offset width : Nat}
    (pc : curr.pc = p.code + BitVec.ofNat 64 offset) (size : (reviewed offset).2.1.bytes.length = width)
    (noAccess : Snappy.GetUncompressedLength.RISCV64.wrapperData curr (reviewed offset).2.2 = []) :
    observed curr (reviewed offset) = Snappy.ReadLength.RISCV64.site p.code offset width := by
  unfold observed Snappy.ReadLength.RISCV64.site
  rw [pc, size, noAccess]

theorem decodeStatus {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (pc : cursor.cpu.pc = start.place.code + 98#64) :
    ∃ after : Cursor start,
      Step start.place.code (Snappy.ReadLength.RISCV64.site start.place.code 98 2) cursor.machine after.machine ∧
      after.cpu.pc = start.place.code + (if cursor.cpu.reg 10#5 = 0#64 then 100#64 else 118#64) ∧
      (∀ r, after.cpu.reg r = cursor.cpu.reg r) ∧ after.memory = cursor.memory := by
  have target : cursor.cpu.pc + (((10 : BitVec 8) ++ 0#1).signExtend 13).signExtend 64 =
      start.place.code + 118#64 := by
    rw [pc, BitVec.add_assoc]
    rfl
  have profile := cursorProfile entry cursor
  have ran := retireBNEZAt cursor.machine cursor.cpu cursor.registers _ profile.misaValue
    (by decide +kernel) 10 rfl (evenPC entry target (by decide))
  obtain ⟨after, retired, shape, memory⟩ := advanceRegister entry cursor (site := reviewed 98) rfl pc ran (fun _ _ => rfl)
  refine ⟨after, (noData pc rfl rfl) ▸ retired, ?_, ?_, memory⟩
  · rw [shape]
    change (if cursor.cpu.reg 10#5 = 0#64 then (cursor.cpu.advance 2).pc else _) = _
    rw [target]
    have next : (cursor.cpu.advance 2).pc = start.place.code + 100#64 := by
      change cursor.cpu.pc + 2#64 = _
      rw [pc, BitVec.add_assoc]
      rfl
    rw [next]
    by_cases zero : cursor.cpu.reg 10#5 = 0#64 <;> simp only [zero, ite_true, ite_false]
  · intro r
    rw [shape]
    rfl

theorem refuseCapacity {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (pc : cursor.cpu.pc = start.place.code + 116#64) :
    ∃ after : Cursor start,
      Step start.place.code (Snappy.ReadLength.RISCV64.site start.place.code 116 2) cursor.machine after.machine ∧
      after.cpu.pc = start.place.code + 118#64 ∧ after.cpu.reg 10#5 = 1#64 ∧
      after.cpu.reg 2#5 = cursor.cpu.reg 2#5 ∧ after.memory = cursor.memory := by
  obtain ⟨after, retired, shape, memory⟩ := advanceRegister entry cursor (site := reviewed 116) rfl pc
    (retireLI cursor.machine cursor.cpu cursor.registers 10 1) (keepsWrite cursor.cpu 10 _ (by decide))
  refine ⟨after, (noData pc rfl rfl) ▸ retired, ?_, ?_, ?_, memory⟩
  · simp [shape, CPU.advance, pc_put, pc, BitVec.add_assoc]
  · simp [shape, reg_put]
  · simp [shape, reg_put]

theorem finishReturn {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (pc : cursor.cpu.pc = start.place.code + 118#64)
    (sp : cursor.cpu.reg 2#5 = start.place.stack.base) (saved : FrameSaved start cursor.memory) :
    ∃ after : Cursor start, Path start.place.code (returnTrace start.place) cursor.machine after.machine ∧
      after.cpu.pc = start.view.reg 1#5 ∧ after.cpu.reg 10#5 = cursor.cpu.reg 10#5 ∧
      after.cpu.reg 2#5 = start.view.reg 2#5 ∧
      (∀ r : Reg, r ∈ preservedWords → after.cpu.reg r = start.view.reg r) ∧ after.memory = cursor.memory := by
  obtain ⟨restored, path, resume, regs, mem⟩ := restoreFrame entry cursor pc sp saved
  have ra : restored.cpu.reg 1#5 = start.view.reg 1#5 := by rw [regs, ite_eq_left (by decide : 1#5 ∈ preservedWords)]
  have st : restored.cpu.reg 2#5 = start.place.stack.base := by
    rw [regs, ite_eq_right (by decide : 2#5 ∉ preservedWords)]
    exact sp
  obtain ⟨after, returned, exitPC, results, memory⟩ := returnToCaller entry restored resume st ra
  refine ⟨after, path.append returned, exitPC, ?_, ?_, ?_, memory.trans mem⟩
  · rw [results, ite_eq_right (by decide : (10#5 : Reg) ≠ 2#5), regs,
      ite_eq_right (by decide : 10#5 ∉ preservedWords)]
  · rw [results, ite_eq_left rfl]
  · intro r member
    have distinct : r ≠ 2#5 := by intro eq; exact (by decide : 2#5 ∉ preservedWords) (eq ▸ member)
    rw [results, ite_eq_right distinct, regs, ite_eq_left member]

end Snappy.Uncompress.RISCV64
