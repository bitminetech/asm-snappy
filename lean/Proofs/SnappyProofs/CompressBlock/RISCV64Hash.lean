import SnappyProofs.CompressBlock.RISCV64Setup
import SnappyProofs.CompressBlock.RISCV64Word
import SnappyProofs.CompressBlock.TableCapacity

noncomputable section

namespace Snappy.CompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.Compress.RISCV64.Encoder
open Snappy.ReadLength.RISCV64 (Event)

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

inductive HashSlot where
  | initial
  | next
  | beforeRefresh
  | refresh
  | retry

def HashSlot.offset : HashSlot → Nat
  | .initial => 136
  | .next => 218
  | .beforeRefresh => 642
  | .refresh => 696
  | .retry => 800

def HashSlot.input : HashSlot → Reg
  | .refresh => 31
  | _ => 7

def HashSlot.output : HashSlot → Reg
  | .beforeRefresh | .refresh => 7
  | _ => 26

private def multiply : HashSlot → Site
  | .initial => ⟨136, .base 0x03b38d3b, .MULW (.Regidx 27, .Regidx 7, .Regidx 26)⟩
  | .next => ⟨218, .base 0x03b38d3b, .MULW (.Regidx 27, .Regidx 7, .Regidx 26)⟩
  | .beforeRefresh => ⟨642, .base 0x03b383bb, .MULW (.Regidx 27, .Regidx 7, .Regidx 7)⟩
  | .refresh => ⟨696, .base 0x03bf83bb, .MULW (.Regidx 27, .Regidx 31, .Regidx 7)⟩
  | .retry => ⟨800, .base 0x03b38d3b, .MULW (.Regidx 27, .Regidx 7, .Regidx 26)⟩

private def shift : HashSlot → Site
  | .initial => ⟨140, .base 0x016d5d3b, .RTYPEW (.Regidx 22, .Regidx 26, .Regidx 26, .SRLW)⟩
  | .next => ⟨222, .base 0x016d5d3b, .RTYPEW (.Regidx 22, .Regidx 26, .Regidx 26, .SRLW)⟩
  | .beforeRefresh => ⟨646, .base 0x0163d3bb, .RTYPEW (.Regidx 22, .Regidx 7, .Regidx 7, .SRLW)⟩
  | .refresh => ⟨700, .base 0x0163d3bb, .RTYPEW (.Regidx 22, .Regidx 7, .Regidx 7, .SRLW)⟩
  | .retry => ⟨804, .base 0x016d5d3b, .RTYPEW (.Regidx 22, .Regidx 26, .Regidx 26, .SRLW)⟩

private theorem hashRows (slot : HashSlot) :
    (multiply slot).offset = slot.offset ∧
    (multiply slot).encoding.bytes.length = 4 ∧
    (multiply slot).instruction = .MULW (.Regidx 27, .Regidx slot.input, .Regidx slot.output) ∧
    siteAt (multiply slot).offset = some (multiply slot) ∧
    (shift slot).offset = slot.offset + 4 ∧
    (shift slot).encoding.bytes.length = 4 ∧
    (shift slot).instruction = .RTYPEW (.Regidx 22, .Regidx slot.output, .Regidx slot.output, .SRLW) ∧
    siteAt (shift slot).offset = some (shift slot) := by
  cases slot <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem hashRegs (slot : HashSlot) : slot.output ≠ 0 ∧ (22 : Reg) ≠ slot.output := by
  cases slot <;> decide

@[simp] private theorem reg_advance (s : CPU) (n : Nat) (r : Reg) :
    (s.advance n).reg r = s.reg r := rfl

private theorem sign_extend_low (word : BitVec 32) : (word.signExtend 64).setWidth 32 = word := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  simp [BitVec.getElem_signExtend, h, (by omega : i < 64)]

def hashValue (word : BitVec 32) (level : Nat) : BitVec 32 :=
  (word * 0x1e35a7bd#32) >>> tableShift level

theorem hashFits (word : BitVec 32) {level : Nat} (bound : level ≤ 6) :
    (hashValue word level).toNat < tableCapacity level :=
  tableIndex_in_bounds _ bound

def hashTrace (code : Addr) (slot : HashSlot) : List Event :=
  [Snappy.ReadLength.RISCV64.site code slot.offset 4,
   Snappy.ReadLength.RISCV64.site code (slot.offset + 4) 4]

theorem hashPairTrace {start : Call} (entry : Entry image start) (c : Cursor start) (slot : HashSlot)
    (level : Nat) (bound : level ≤ 6) (pc : c.cpu.pc = start.code + BitVec.ofNat 64 slot.offset)
    (multiplier : c.cpu.reg 27 = 0x1e35a7bd#64)
    (distance : c.cpu.reg 22 = BitVec.ofNat 64 (tableShift level)) :
    ∃ after : Cursor start, Path image start.code (hashTrace start.code slot) c.machine after.machine ∧
      after.cpu.pc = start.code + BitVec.ofNat 64 (slot.offset + 8) ∧
      after.cpu.reg slot.output = (hashValue ((c.cpu.reg slot.input).setWidth 32) level).zeroExtend 64 ∧
      (∀ r, r ≠ slot.output → after.cpu.reg r = c.cpu.reg r) ∧ after.memory = c.memory := by
  let x := slot.input
  let y := slot.output
  let mul := multiply slot
  let shr := shift slot
  obtain ⟨mulAt, mulWidth, mulOp, mulRow, shrAt, shrWidth, shrOp, shrRow⟩ := hashRows slot
  have mulPC : c.cpu.pc = start.code + BitVec.ofNat 64 mul.offset := by rw [mulAt]; exact pc
  let product := (c.cpu.reg x).setWidth 32 * (c.cpu.reg 27).setWidth 32
  have mulStep : RegisterRetires c.machine mul.encoding.bytes.length mul.instruction
      ((c.cpu.put y (product.signExtend 64)).advance 4) := by
    rw [mulWidth, mulOp]
    apply retire_register_write _ _ c.registers
    exact execute_MULW_exact _ _ (c.registers.next (c.cpu.advance 4).pc) y x 27
  obtain ⟨a, first, aCPU, aMem⟩ := c.regStep entry mulRow mulPC mulStep
    (scope := scopeDataEmpty (by rw [mulOp]; rfl))
  have shrPC : a.cpu.pc = start.code + BitVec.ofNat 64 shr.offset := by
    rw [aCPU, CPU.advance, pc_put, pc, shrAt, BitVec.add_assoc]
    change start.code + (BitVec.ofNat 64 slot.offset + BitVec.ofNat 64 4) = _
    rw [BitVec.ofNat_add_ofNat]
  have shrStep : RegisterRetires a.machine shr.encoding.bytes.length shr.instruction
      ((a.cpu.put y (((a.cpu.reg y).setWidth 32 >>> ((a.cpu.reg 22).setWidth 5).toNat).signExtend 64)).advance 4) := by
    rw [shrWidth, shrOp]
    apply retire_register_write _ _ a.registers
    exact execute_SRLW_exact _ _ (a.registers.next (a.cpu.advance 4).pc) y y 22
  obtain ⟨after, second, finalCPU, finalMem⟩ := a.regStep entry shrRow shrPC shrStep
    (scope := scopeDataEmpty (by rw [shrOp]; rfl))
  have answer : after.cpu.reg y = (((a.cpu.reg y).setWidth 32 >>> ((a.cpu.reg 22).setWidth 5).toNat).signExtend 64) := by
    rw [finalCPU, reg_advance, reg_put, ite_eq_right (hashRegs slot).1, ite_eq_left rfl]
  have aWord : a.cpu.reg y = product.signExtend 64 := by
    rw [aCPU, reg_advance, reg_put, ite_eq_right (hashRegs slot).1, ite_eq_left rfl]
  have aCount : a.cpu.reg 22 = BitVec.ofNat 64 (tableShift level) := by
    rw [aCPU, reg_advance, reg_put, ite_eq_right (by decide : (22 : Reg) ≠ 0), ite_eq_right (hashRegs slot).2, distance]
  have shiftFits : tableShift level < 2 ^ 5 := by unfold tableShift; omega
  have toShift : ((a.cpu.reg 22).setWidth 5).toNat = tableShift level := by
    rw [aCount]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : tableShift level < 2 ^ 64), Nat.mod_eq_of_lt shiftFits]
  have valid := hashFits ((c.cpu.reg x).setWidth 32) bound
  have small := (tableCapacity_bounds bound).2
  have zeroHigh : (hashValue ((c.cpu.reg x).setWidth 32) level).msb = false :=
    BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
  have ev0 : observed c.cpu mul = Snappy.ReadLength.RISCV64.site start.code slot.offset 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [pc, mulWidth, mulOp]
    rfl
  have ev1 : observed a.cpu shr = Snappy.ReadLength.RISCV64.site start.code (slot.offset + 4) 4 := by
    unfold observed Snappy.ReadLength.RISCV64.site
    rw [shrPC, shrAt, shrWidth, shrOp]
    rfl
  refine ⟨after, .next (ev0 ▸ first) (.next (ev1 ▸ second) (.done _)), ?_, ?_, ?_, finalMem.trans aMem⟩
  · rw [finalCPU, CPU.advance, pc_put, shrPC, shrAt, BitVec.add_assoc]
    change start.code + (BitVec.ofNat 64 (slot.offset + 4) + BitVec.ofNat 64 4) = _
    rw [BitVec.ofNat_add_ofNat]
  · rw [answer, aWord, sign_extend_low, toShift]
    have productEq : product = ((c.cpu.reg x).setWidth 32) * 0x1e35a7bd#32 := by
      unfold product
      rw [multiplier]
      rfl
    rw [productEq, ← hashValue, BitVec.signExtend_eq_setWidth_of_msb_false zeroHigh]
  · intro r keep
    have keepY : r ≠ y := keep
    by_cases zero : r = (0 : Reg)
    · subst r; rw [reg_zero, reg_zero]
    · simp only [finalCPU, aCPU, reg_advance, reg_put, ite_eq_right zero, ite_eq_right keepY]

theorem hashPair {start : Call} (entry : Entry image start) (c : Cursor start) (slot : HashSlot)
    (level : Nat) (bound : level ≤ 6) (pc : c.cpu.pc = start.code + BitVec.ofNat 64 slot.offset)
    (multiplier : c.cpu.reg 27 = 0x1e35a7bd#64)
    (distance : c.cpu.reg 22 = BitVec.ofNat 64 (tableShift level)) :
    ∃ after : Cursor start, ∃ trace, Path image start.code trace c.machine after.machine ∧ trace.length = 2 ∧
      after.cpu.pc = start.code + BitVec.ofNat 64 (slot.offset + 8) ∧
      after.cpu.reg slot.output = (hashValue ((c.cpu.reg slot.input).setWidth 32) level).zeroExtend 64 ∧
      (∀ r, r ≠ slot.output → after.cpu.reg r = c.cpu.reg r) ∧ after.memory = c.memory := by
  obtain ⟨after, ran, finalPC, value, keep, memory⟩ := hashPairTrace entry c slot level bound pc multiplier distance
  exact ⟨after, _, ran, rfl, finalPC, value, keep, memory⟩

end Snappy.CompressBlock.RISCV64
