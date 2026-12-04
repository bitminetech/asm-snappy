import SnappyProofs.Crc32c.X86_64Setup

namespace Snappy.Crc32c.X86_64

open X86

/-- Fixed ABI/system state across the leaf. Undefined flags and their oracle
cursor are characterized separately from the preserved caller state. -/
def callerView (s : Cpu) : Cpu :=
  { s with
    regs := { s.regs with rax := 0, rcx := 0, rdx := 0, r8 := 0, r9 := 0, rsp := 0 }
    rip := 0
    flags := { (default : Flags) with df := s.flags.df }
    mem := default
    oracle := default
    ms := none }

def draws (index : Nat) : Nat :=
  if index = 12 then 3 else if index ∈ [9, 10, 13, 16, 19] then 1 else 0

def straightSites : List Nat :=
  [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19]

structure StraightShape (index : Nat) (s : Cpu) : Prop where
  live : (executeAt index s).ms = none
  pc : (executeAt index s).rip = s.rip + BitVec.ofNat 64 sites[index]!.instruction.len
  mem : (executeAt index s).mem =
    if index = 18 then s.mem.writeSize .q s.regs.rsi s.regs.rax else s.mem
  stack : (executeAt index s).regs.rsp = s.regs.rsp
  abi : callerView (executeAt index s) = callerView s
  oracleBits : (executeAt index s).oracle.bits = s.oracle.bits
  oracleCount : (executeAt index s).oracle.cursor = s.oracle.cursor + draws index

private theorem shift_direction (kind : ShiftKind) (sz : Size) (a res : Val) (n : Nat)
    (cfU ofU afU : Bool) (f : Flags) :
    (Flags.shiftFlags kind sz a res n cfU ofU afU f).df = f.df := rfl

private theorem rotate_direction (kind : RotKind) (sz : Size) (a res : Val) (n t : Nat)
    (ofU : Bool) (f : Flags) :
    (Flags.rotFlags kind sz a res n t ofU f).df = f.df := rfl

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
theorem straight_shape {index : Nat} {s : Cpu} (valid : index ∈ straightSites) (live : s.ms = none) :
    StraightShape index s := by
  simp only [straightSites, List.mem_cons, List.not_mem_nil, or_false] at valid
  rcases valid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    constructor <;>
    simp [executeAt, sites, step, Cpu.stopped, live, wellFormed2, Operand.isMem, memArg,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
      Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.get, Regs.set, Value.writeView, Value.trunc_q,
      Flags.add, Flags.sub, Flags.inc, Flags.logic, Flags.fromResult, shift_direction,
      Flags.shiftCount, rotate_direction, Flags.rotMasked, Oracle.draw, callerView, draws,
      Ea.addr, Ea.offset, Nat.add_assoc]

end Snappy.Crc32c.X86_64
