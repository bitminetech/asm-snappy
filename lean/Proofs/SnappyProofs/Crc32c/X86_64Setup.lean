import SnappyProofs.Crc32c.X86_64Image
import SnappyProofs.Crc32c.X86_64Arithmetic

namespace Snappy.Crc32c.X86_64

open X86

abbrev Word := BitVec 32

def executeAt (index : Nat) (s : Cpu) : Cpu := step sites[index]!.instruction s

def startWord (s : Cpu) : Val := s.mem.readSize .q s.regs.rdi

def lengthWord (s : Cpu) : Val := s.mem.readSize .q (s.regs.rdi + 8#64)

def enterLoop (s : Cpu) : Cpu :=
  executeAt 4 (executeAt 3 (executeAt 2 (executeAt 1 (executeAt 0 s))))

structure SetupResult (s : Cpu) : Prop where
  pc : (enterLoop s).rip = s.rip + 22#64
  mem : (enterLoop s).mem = s.mem
  live : (enterLoop s).ms = none
  cursor : (enterLoop s).regs.rdx = startWord s
  finish : (enterLoop s).regs.r8 = startWord s + lengthWord s
  table : (enterLoop s).regs.r9 = s.rip + BitVec.ofNat 64 tableOffset
  remainder : (enterLoop s).regs.rax = 0xffffffff#64
  descriptor : (enterLoop s).regs.rdi = s.regs.rdi
  output : (enterLoop s).regs.rsi = s.regs.rsi
  stack : (enterLoop s).regs.rsp = s.regs.rsp

set_option maxHeartbeats 700000 in
theorem enter_result (s : Cpu) (live : s.ms = none) : SetupResult s := by
  have result : enterLoop s =
      { s with
        rip := s.rip + 22#64
        regs := { s.regs with
          rdx := startWord s
          r8 := lengthWord s + startWord s
          r9 := s.rip + BitVec.ofNat 64 tableOffset
          rax := 0xffffffff#64 }
        flags := Flags.add .q (lengthWord s) (startWord s) s.flags } := by
    have mask : Value.trunc .d 0xffffffff#64 = 0xffffffff#64 := by decide +kernel
    simp [enterLoop, executeAt, sites, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg, Cpu.setReg, Cpu.setRip,
      Cpu.setFlags, Flags.addResult, Regs.get, Regs.set, Value.writeView, Value.trunc_q,
      Ea.addr, Ea.offset, memArg, startWord, lengthWord, tableOffset, mask,
      BitVec.add_assoc]
  exact ⟨by rw [result], by rw [result], by rw [result]; exact live, by rw [result],
    by rw [result, BitVec.add_comm], by rw [result], by rw [result], by rw [result], by rw [result], by rw [result]⟩

def compareCursor (s : Cpu) : Cpu := executeAt 5 s

theorem compare_result (s : Cpu) (live : s.ms = none) :
    compareCursor s =
      { s with
        rip := s.rip + 3#64
        flags := Flags.sub .q s.regs.rdx s.regs.r8 s.flags } := by
  simp [compareCursor, executeAt, sites, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.setFlags, Cpu.setRip, Cpu.getReg, Value.trunc_q, Regs.get]

def branch (s : Cpu) : Cpu := executeAt 6 (compareCursor s)

theorem branch_result (s : Cpu) (live : s.ms = none)
    (validTarget : canonical (s.rip + 30#64) = true) :
    branch s =
      { s with
        rip := s.rip + (if s.regs.r8.toNat ≤ s.regs.rdx.toNat then 30#64 else 5#64)
        flags := Flags.sub .q s.regs.rdx s.regs.r8 s.flags } := by
  unfold branch
  rw [compare_result s live]
  have condition := compare_carry s.regs.rdx s.regs.r8 s.flags
  simp [executeAt, sites, step, Cpu.stopped, live, condition, Cpu.setRipChecked, Cpu.setRip,
    BitVec.add_assoc, validTarget]
  split <;> simp_all

end Snappy.Crc32c.X86_64
