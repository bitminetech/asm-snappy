import X86.Semantics

namespace Snappy.GetUncompressedLength.X86_64

open X86

def prefixOperand (base : GPR) (offset : Val) : Operand :=
  .mem { base := some base, disp := offset }

/-- The decoded wrapper entry through the local CALL, including the two
portable-header loads and the stack span and result-pointer preparation. -/
def beforeReadLength (s : Cpu) : Cpu :=
  let save := step ⟨.push .q (.reg .rbx), 1⟩ s
  let reserve := step ⟨.bin .sub .q (.reg .rsp) (.imm 32), 4⟩ save
  let output := step ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩ reserve
  let offset := step ⟨.mov .q (.reg .rax) (prefixOperand .rdi 8), 4⟩ output
  let payload := step ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩ offset
  let spanBase := step ⟨.mov .q (prefixOperand .rsp 0) (.reg .rax), 4⟩ payload
  let count := step ⟨.mov .q (.reg .rax) (prefixOperand .rdi 16), 4⟩ spanBase
  let spanCount := step ⟨.mov .q (prefixOperand .rsp 8) (.reg .rax), 5⟩ count
  let spanArgument := step ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩ spanCount
  let resultArgument := step ⟨.lea .q .rsi { base := some .rsp, disp := 16 }, 5⟩ spanArgument
  step ⟨.call (.rel 0xfffffffffffff8e7), 5⟩ resultArgument

set_option maxHeartbeats 1500000 in
/-- The relative call enters the length reader with pointers to the local
span and result, and pushes the wrapper continuation address. The statement
keeps each memory read in program order, so even aliasing is represented. -/
theorem beforeReadLength_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 0xfffffffffffff910#64) = true) :
    let frame := s.regs.rsp - 40#64
    let saved := s.mem.writeSize .q (s.regs.rsp - 8#64) s.regs.rbx
    let pointer := saved.readSize .q (s.regs.rdi + 8#64) + s.regs.rdi
    let span := saved.writeSize .q frame pointer
    let count := span.readSize .q (s.regs.rdi + 16#64)
    let out := beforeReadLength s
    out.ms = none ∧ out.rip = s.rip + 0xfffffffffffff910#64 ∧
      out.regs.rdi = frame ∧ out.regs.rsi = frame + 16#64 ∧
      out.regs.rsp = frame - 8#64 ∧ out.regs.rbx = s.regs.rsi ∧
      out.mem = (span.writeSize .q (frame + 8#64) count).writeSize .q
        (frame - 8#64) (s.rip + 41#64) := by
  simp [beforeReadLength, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.push, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.readMem, Cpu.writeMem, Value.writeView, Flags.addResult, Flags.subResult, Regs.get,
    Regs.set, prefixOperand, Ea.addr, Ea.offset, Size.bytes, BitVec.add_assoc, BitVec.sub_sub, target]

end Snappy.GetUncompressedLength.X86_64
