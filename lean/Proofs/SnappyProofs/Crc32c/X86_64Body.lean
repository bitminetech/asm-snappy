import SnappyProofs.Crc32c.X86_64Setup
import SnappyProofs.Crc32c.Table

namespace Snappy.Crc32c.X86_64

open X86
open SnappyProofs.Crc32c (linkedTableStep)

def payloadByte (s : Cpu) : UInt8 := UInt8.ofBitVec (s.mem.read s.regs.rdx)

def indexWord (s : Cpu) : BitVec 8 :=
  ((s.regs.rax.setWidth 32) ^^^ (payloadByte s).toBitVec.setWidth 32).setWidth 8

def tableIndex (s : Cpu) : Fin 256 := ⟨(indexWord s).toNat, (indexWord s).isLt⟩

def chooseIndex (s : Cpu) : Cpu :=
  executeAt 10 (executeAt 9 (executeAt 8 (executeAt 7 s)))

theorem choose_index (s : Cpu) (live : s.ms = none) :
    (chooseIndex s).regs.rcx = (indexWord s).setWidth 64 := by
  have byteMask : Value.trunc .d 255#64 = 255#64 := by decide +kernel
  have readByte : s.mem.readSize .b s.regs.rdx = (s.mem.read s.regs.rdx).setWidth 64 := by
    change (0#64 ||| (s.mem.read s.regs.rdx).setWidth 64) = _
    simp
  simp [chooseIndex, executeAt, sites, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Cpu.setFlags, Cpu.undefBit, Regs.get, Regs.set, Value.writeView, Value.zext,
    memArg, Ea.addr, Ea.offset, indexWord, payloadByte, readByte, byteMask,
    truncated .b, truncated .d]
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro bit bound
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_xor,
    decide_eq_true bound, Bool.true_and]
  by_cases low : bit < 8
  · have small : bit < 32 := by omega
    have mask : (255#64).getLsbD bit = true := by
      change (Size.mask .b).getLsbD bit = true
      exact Size.mask_getLsbD_low .b bit low
    simp [low, small, mask, Bool.xor_comm]
  · have mask : (255#64).getLsbD bit = false := by
      change (Size.mask .b).getLsbD bit = false
      exact Size.mask_getLsbD_high .b bit (Nat.le_of_not_lt low)
    simp [low, mask, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt low)]

theorem choose_cursor (s : Cpu) (live : s.ms = none) :
    (chooseIndex s).regs.rdx = s.regs.rdx + 1#64 := by
  simp [chooseIndex, executeAt, sites, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Regs.get, Regs.set, Value.writeView, Flags.addResult, Value.trunc_q, memArg]

theorem lookup_table {base : Val} {s : Cpu} (index : Fin 256)
    (live : s.ms = none) (img : ImageLoaded base s.mem)
    (table : s.regs.r9 = base + BitVec.ofNat 64 tableOffset)
    (selected : s.regs.rcx = BitVec.ofNat 64 index.val) :
    (executeAt 11 s).regs.rcx = (SnappyModels.Crc32c.tableWords[index.val]!).toBitVec.setWidth 64 := by
  have target : s.regs.r9 + s.regs.rcx * 4#64 =
      base + BitVec.ofNat 64 (tableOffset + 4 * index.val) := by
    rw [table, selected, BitVec.add_assoc]
    congr 1
    rw [BitVec.ofNat_mul_ofNat index.val 4, BitVec.ofNat_add_ofNat, Nat.mul_comm index.val]
  have value := img.table index
  simp [executeAt, sites, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.readMem, Cpu.setReg, Cpu.setRip,
    Regs.get, Regs.set, Value.writeView, Ea.addr, Ea.offset, Scale.toVal, target, value,
    truncated .d]

theorem update_word (s : Cpu) (live : s.ms = none) :
    (executeAt 13 (executeAt 12 s)).regs.rax =
      (((s.regs.rax.setWidth 32) >>> 8) ^^^ s.regs.rcx.setWidth 32).setWidth 64 := by
  have shift (word : Word) : ((word.setWidth 64) >>> 8).setWidth 32 = word >>> 8 := by
    rw [← BitVec.setWidth_ushiftRight (by decide : 32 ≤ 64)]
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  simp [executeAt, sites, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Cpu.undefBit, Regs.get, Regs.set, Value.writeView, Flags.shiftCount, truncated .d,
    shift, -BitVec.setWidth_ushiftRight]

end Snappy.Crc32c.X86_64
