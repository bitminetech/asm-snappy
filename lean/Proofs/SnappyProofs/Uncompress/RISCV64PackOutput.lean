import SnappyProofs.Uncompress.RISCV64PackSource

noncomputable section

namespace Snappy.Uncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.GetUncompressedLength.RISCV64 (stackAddress stackArgImmediate retireStackArgument retireLinkedCall)
open Snappy.ReadLength.RISCV64 (Event pcEven_offset)

def packOutputTrace (p : Placement) : List Event :=
  [Snappy.ReadLength.RISCV64.site p.code 82 4,
   Snappy.ReadLength.RISCV64.site p.code 86 2 [⟨.write, p.stackAt 96, 8⟩],
   Snappy.ReadLength.RISCV64.site p.code 88 2 [⟨.write, p.stackAt 104, 8⟩],
   Snappy.ReadLength.RISCV64.site p.code 90 2,
   Snappy.ReadLength.RISCV64.site p.code 92 2,
   Snappy.ReadLength.RISCV64.site p.code 94 4]

def outputMemory (p : Placement) (cpu : CPU) (memory : Memory) : Memory :=
  (memory.write64 (p.stackAt 96) (cpu.reg 9 + 24#64)).write64 (p.stackAt 104) (cpu.reg 7)

private theorem noDataEvent {p : Placement} {cpu : CPU} {offset width : Nat}
    (pc : cpu.pc = p.code + BitVec.ofNat 64 offset)
    (bytes : (reviewed offset).2.1.bytes.length = width)
    (none : Snappy.GetUncompressedLength.RISCV64.wrapperData cpu (reviewed offset).2.2 = []) :
    observed cpu (reviewed offset) = Snappy.ReadLength.RISCV64.site p.code offset width := by
  unfold observed Snappy.ReadLength.RISCV64.site
  rw [pc, bytes, none]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 6000 in
theorem packOutput {start : Invocation} (entry : Entry start) (cursor : Cursor start)
    (pc : cursor.cpu.pc = start.place.code + 82#64) (sp : cursor.cpu.reg 2#5 = start.place.stack.base) :
    ∃ after : Cursor start, Path start.place.code (packOutputTrace start.place) cursor.machine after.machine ∧
      after.cpu.pc = decoderBase start.place.code ∧ after.cpu.reg 1#5 = start.place.code + 98#64 ∧
      after.cpu.reg 10#5 = start.place.stackAt 80 ∧ after.cpu.reg 11#5 = start.place.stackAt 96 ∧
      (∀ r : Reg, r ≠ 1#5 → r ≠ 5#5 → r ≠ 10#5 → r ≠ 11#5 → after.cpu.reg r = cursor.cpu.reg r) ∧
      after.memory = outputMemory start.place cursor.cpu cursor.memory := by
  obtain ⟨pointer, e82, c82, m82⟩ := advanceRegister entry cursor (site := reviewed 82) rfl pc
    (retireADDI cursor.machine cursor.cpu cursor.registers 5 9 24) (keepsWrite cursor.cpu 5 _ (by decide))
  have pc86 : pointer.cpu.pc = start.place.code + 86#64 := by
    simp [c82, CPU.advance, pc_put, pc, BitVec.add_assoc]
  have sp86 : pointer.cpu.reg 2#5 = start.place.stack.base := by simp [c82, reg_put, sp]
  obtain ⟨a96, inside96, align96⟩ := frameAddress entry ⟨12, by decide⟩ sp86
  change stackAddress pointer.cpu 12 = start.place.stackAt 96 at a96
  obtain ⟨base, e86, c86, m86⟩ := storeStackAt entry pointer (site := reviewed 86) rfl pc86 12 5
    ⟨rfl, rfl⟩ (a96.symm ▸ inside96) (a96.symm ▸ align96)
  have pc88 : base.cpu.pc = start.place.code + 88#64 := by
    simp [c86, CPU.advance, pc86, BitVec.add_assoc]
  have sp88 : base.cpu.reg 2#5 = start.place.stack.base := by simp [c86, sp86]
  obtain ⟨a104, inside104, align104⟩ := frameAddress entry ⟨13, by decide⟩ sp88
  change stackAddress base.cpu 13 = start.place.stackAt 104 at a104
  obtain ⟨count, e88, c88, m88⟩ := storeStackAt entry base (site := reviewed 88) rfl pc88 13 7
    ⟨rfl, rfl⟩ (a104.symm ▸ inside104) (a104.symm ▸ align104)
  have pc90 : count.cpu.pc = start.place.code + 90#64 := by
    simp [c88, CPU.advance, pc88, BitVec.add_assoc]
  obtain ⟨src, e90, c90, m90⟩ := advanceRegister entry count (site := reviewed 90) rfl pc90
    (retireStackArgument count.machine count.cpu count.registers 2 10 20 rfl) (keepsWrite count.cpu 10 _ (by decide))
  have pc92 : src.cpu.pc = start.place.code + 92#64 := by
    simp [c90, CPU.advance, pc_put, pc90, BitVec.add_assoc]
  obtain ⟨dest, e92, c92, m92⟩ := advanceRegister entry src (site := reviewed 92) rfl pc92
    (retireStackArgument src.machine src.cpu src.registers 3 11 24 rfl) (keepsWrite src.cpu 11 _ (by decide))
  have pc94 : dest.cpu.pc = start.place.code + 94#64 := by
    simp [c92, CPU.advance, pc_put, pc92, BitVec.add_assoc]
  have target : dest.cpu.pc + (-1934 : BitVec 21).signExtend 64 = decoderBase start.place.code := by
    rw [pc94, decoderBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have even : Sail.BitVec.access (decoderBase start.place.code) 0 = 0#1 := by
    rw [decoderBase, BitVec.sub_eq_add_neg]
    exact pcEven_offset (by have := entry.codeAlign; omega)
      (by decide : (-1840#64 : Addr).toNat % 2 = 0)
  have features := cursorProfile entry dest
  have preserves : Keeps dest.cpu {dest.cpu.put 1 (dest.cpu.advance 4).pc with
      pc := dest.cpu.pc + (-1934 : BitVec 21).signExtend 64} :=
    keepsSetPC (keepsWrite dest.cpu 1 (dest.cpu.advance 4).pc (by decide)) _
  obtain ⟨after, e94, c94, m94⟩ := advanceRegister entry dest (site := reviewed 94) rfl pc94
    (retireLinkedCall dest.machine dest.cpu dest.registers (-1934) _ features.misaValue (by decide +kernel)
      (target.symm ▸ even)) preserves
  have event86 : observed pointer.cpu (reviewed 86) = Snappy.ReadLength.RISCV64.site start.place.code 86 2
      [⟨.write, start.place.stackAt 96, 8⟩] := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc86]
    change _ ++ ([⟨.write, stackAddress pointer.cpu 12, 8⟩] : Event) = _
    rw [a96]
    rfl
  have event88 : observed base.cpu (reviewed 88) = Snappy.ReadLength.RISCV64.site start.place.code 88 2
      [⟨.write, start.place.stackAt 104, 8⟩] := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc88]
    change _ ++ ([⟨.write, stackAddress base.cpu 13, 8⟩] : Event) = _
    rw [a104]
    rfl
  have ret : (dest.cpu.advance 4).pc = start.place.code + 98#64 := by
    simp [CPU.advance, pc94, BitVec.add_assoc]
  have spSrc : src.cpu.reg 2#5 = start.place.stack.base := by simp [c90, c88, reg_put, sp88]
  have spCount : count.cpu.reg 2#5 = start.place.stack.base := by simp [c88, sp88]
  have callCPU : after.cpu =
      { dest.cpu.put 1 (dest.cpu.advance 4).pc with pc := dest.cpu.pc + (-1934 : BitVec 21).signExtend 64 } := c94
  have retProjection (r : Reg) : after.cpu.reg r = (dest.cpu.put 1 (dest.cpu.advance 4).pc).reg r := by
    have gp := congrArg CPU.gprs callCPU
    change after.cpu.gprs = (dest.cpu.put 1 (dest.cpu.advance 4).pc).gprs at gp
    unfold CPU.reg
    rw [gp]
  have arg1 : after.cpu.reg 10#5 = start.place.stackAt 80 := by
    rw [retProjection, c92, c90]
    simp [reg_put, spCount, stackArgImmediate, Placement.stackAt]
  have arg2 : after.cpu.reg 11#5 = start.place.stackAt 96 := by
    rw [retProjection, c92]
    simp [reg_put, spSrc, stackArgImmediate, Placement.stackAt]
  have returned : after.cpu.reg 1#5 = start.place.code + 98#64 := by
    rw [retProjection]
    simp [reg_put, ret]
  have gps : ∀ r : Reg, r ≠ 1#5 → r ≠ 5#5 → r ≠ 10#5 → r ≠ 11#5 → after.cpu.reg r = cursor.cpu.reg r := by
    intro r ra t0 a0 a1
    by_cases zero : r = 0#5
    · subst r
      exact (reg_zero _).trans (reg_zero _).symm
    · have z : r ≠ (0 : Reg) := zero
      rw [retProjection, reg_put, ite_eq_right z, ite_eq_right (show r ≠ (1 : Reg) from ra),
        c92, registerAdvance, reg_put, ite_eq_right z, ite_eq_right (show r ≠ (11 : Reg) from a1),
        c90, registerAdvance, reg_put, ite_eq_right z, ite_eq_right (show r ≠ (10 : Reg) from a0),
        c88, registerAdvance, c86, registerAdvance, c82, registerAdvance, reg_put, ite_eq_right z,
        ite_eq_right (show r ≠ (5 : Reg) from t0)]
  have pointerValue : pointer.cpu.reg 5#5 = cursor.cpu.reg 9#5 + 24#64 := by simp [c82, reg_put]
  have lengthValue : base.cpu.reg 7#5 = cursor.cpu.reg 7#5 := by simp [c86, c82, reg_put]
  refine ⟨after, ?_, ?_, returned, arg1, arg2, gps, ?_⟩
  · exact .cons ((noDataEvent pc rfl rfl) ▸ e82) (.cons (event86 ▸ e86) (.cons (event88 ▸ e88)
      (.cons ((noDataEvent pc90 rfl rfl) ▸ e90) (.cons ((noDataEvent pc92 rfl rfl) ▸ e92)
        (.cons ((noDataEvent pc94 rfl rfl) ▸ e94) (.empty _ _))))))
  · exact (congrArg CPU.pc callCPU).trans target
  · rw [m94, m92, m90, m88, a104, (show base.cpu.reg 7 = _ from lengthValue), m86, a96,
      (show pointer.cpu.reg 5 = _ from pointerValue), m82]
    rfl

end Snappy.Uncompress.RISCV64
