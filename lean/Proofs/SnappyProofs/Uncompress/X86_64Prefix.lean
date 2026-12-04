import SnappyProofs.Uncompress.X86_64Spans
import SnappyProofs.GetUncompressedLength.X86_64ReplayPrefix

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.GetUncompressedLength.X86_64 (prefixInstructions prefixOffsets prefixState)

def readerPreparation (cpu : Cpu) : Cpu := step readerCall (prefixState cpu 10)

theorem prefix_sites : ∀ i : Fin 10, CheckedSite prefixOffsets[i.val]! prefixInstructions[i.val]! := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem reader_preparation_effect (cpu : Cpu) (live : cpu.ms = none)
    (target : canonical (readerBase cpu.rip) = true) :
    let frame := cpu.regs.rsp - 40#64
    let saved := cpu.mem.writeSize .q (cpu.regs.rsp - 8#64) cpu.regs.rbx
    let pointer := saved.readSize .q (cpu.regs.rdi + 8#64) + cpu.regs.rdi
    let span := saved.writeSize .q frame pointer
    let count := span.readSize .q (cpu.regs.rdi + 16#64)
    let out := readerPreparation cpu
    out.ms = none ∧ out.rip = readerBase cpu.rip ∧
      out.regs.rdi = frame ∧ out.regs.rsi = frame + 16#64 ∧
      out.regs.rsp = frame - 8#64 ∧ out.regs.rbx = cpu.regs.rsi ∧
      out.mem = (span.writeSize .q (frame + 8#64) count).writeSize .q
        (frame - 8#64) (cpu.rip + 41#64) := by
  have pc : cpu.rip + 18446744073709549776#64 = readerBase cpu.rip := by
    unfold readerBase
    rw [BitVec.sub_eq_add_neg]
    rfl
  simp [readerPreparation, prefixState, prefixInstructions, readerCall, step, Cpu.stopped, live,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.push, Cpu.getReg, Cpu.setReg,
    Cpu.setFlags, Cpu.setRip, Cpu.readMem, Cpu.writeMem, Value.writeView, Flags.addResult, Flags.subResult,
    Regs.get, Regs.set, Ea.addr, Ea.offset, Size.bytes, BitVec.add_assoc, BitVec.sub_sub, pc, target]

end Snappy.Uncompress.X86_64
