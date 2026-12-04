import SnappyProofs.Uncompress.X86_64Spans

namespace Snappy.Uncompress.X86_64

open X86

def decoderPreparation (cpu : Cpu) : Cpu :=
  let skipped := step advanceInput cpu
  let shrunk := step shrinkInput skipped
  let payload := step locateOutput shrunk
  let base := step storeOutputBase payload
  let spans := step storeOutputSize base
  let first := step setSourceSpan spans
  let both := step setOutputSpan first
  step decoderCall both

def decoderWrites (cpu : Cpu) : Mem :=
  let advanced := cpu.mem.writeSize .q cpu.regs.rsp
    (cpu.mem.readSize .q cpu.regs.rsp + cpu.regs.rcx)
  let remaining := advanced.writeSize .q (cpu.regs.rsp + 8#64)
    (advanced.readSize .q (cpu.regs.rsp + 8#64) - cpu.regs.rcx)
  let dst := remaining.writeSize .q (cpu.regs.rsp + 16#64) (cpu.regs.rbx + 24#64)
  let n := dst.writeSize .q (cpu.regs.rsp + 24#64) cpu.regs.rax
  n.writeSize .q (cpu.regs.rsp - 8#64) (cpu.rip + 36#64)

set_option maxHeartbeats 3000000 in
theorem decoder_preparation_effect (cpu : Cpu) (live : cpu.ms = none) (target : Val)
    (targetAddress : cpu.rip + 0xfffffffffffff8da#64 = target)
    (mapped : canonical target = true) :
    let result := decoderPreparation cpu
    result.ms = none ∧ result.rip = target ∧ result.regs.rsp = cpu.regs.rsp - 8#64 ∧
    result.regs.rdi = cpu.regs.rsp ∧ result.regs.rsi = cpu.regs.rsp + 16#64 ∧
    result.regs.rbx = cpu.regs.rbx ∧ result.mem = decoderWrites cpu := by
  simp [decoderPreparation, decoderWrites, advanceInput, shrinkInput, locateOutput,
    storeOutputBase, storeOutputSize, setSourceSpan, setOutputSpan, decoderCall, stackOperand,
    step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.readMem, Cpu.writeMem, Cpu.push, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.addResult, Flags.subResult, Regs.get, Regs.set, Ea.addr, Ea.offset, Value.writeView,
    Size.bytes, BitVec.add_assoc, targetAddress, mapped]

theorem decoder_enter_address (base : Val) :
    (base + 70#64) + 0xfffffffffffff8da#64 = decoderBase base := by
  rw [BitVec.add_assoc, decoderBase, BitVec.sub_eq_add_neg]
  rfl

end Snappy.Uncompress.X86_64
