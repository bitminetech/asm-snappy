import SnappyProofs.Uncompress.X86_64Callees
import SnappyProofs.Uncompress.X86_64GuardFlow
import SnappyProofs.Uncompress.X86_64PrepareDecoder
import SnappyProofs.Uncompress.X86_64Finish

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.GetUncompressedLength.X86_64 (sameMachineFrame)

theorem reader_machine_frame {s : Invocation} {finish : Snappy.ReadLength.X86_64.CallState}
    {steps trace} (entry : Entry s) (reader : ReadTransition s finish steps trace) :
    sameMachineFrame s.cpu finish.cpu := by
  have view := reader.abi.1
  simp only [Snappy.ReadLength.X86_64.frameView, Prod.mk.injEq] at view
  obtain ⟨_, bp, r12, r13, r14, r15, _, _, dir, xmm, mmx, csr, fs, gs⟩ := view
  exact (setupMachineFrame entry).trans ⟨bp, r12, r13, r14, r15, dir, xmm, mmx, csr, fs, gs⟩

theorem decoder_machine_frame {before after : Snappy.UncompressBlock.X86_64.CallState}
    {steps trace} (decoder : DecodeTransition before after steps trace) :
    after.cpu.regs.rbx = before.cpu.regs.rbx ∧ sameMachineFrame before.cpu after.cpu := by
  have view := decoder.abi.2.2.2
  simp only [Snappy.UncompressBlock.X86_64.preserved, Prod.mk.injEq] at view
  obtain ⟨bx, bp, r12, r13, r14, r15, fs, gs, xmm, csr, mmx, dir⟩ := view
  exact ⟨bx, bp, r12, r13, r14, r15, dir, xmm, mmx, csr, fs, gs⟩

theorem status_machine_frame (cpu : Cpu) (delta : Val) (live : cpu.ms = none)
    (target : canonical (cpu.rip + 3#64 + 2#64 + delta) = true) :
    sameMachineFrame cpu
      (step ⟨.jcc .ne delta, 2⟩ (step Snappy.GetUncompressedLength.X86_64.testStatus cpu)) := by
  rw [branch_on_status cpu delta live target]
  simp [sameMachineFrame, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Flags.logic, Flags.fromResult]

theorem limit_machine_frame (cpu : Cpu) (live : cpu.ms = none) :
    sameMachineFrame cpu (limitInputs cpu) := by
  unfold limitInputs
  rw [loadDeclared_effect _ live, loadConsumed_effect, loadCapacity_effect]
  · simp [sameMachineFrame, Cpu.setReg, Regs.set, Cpu.setRip]
  · exact live
  · exact live

theorem fixed_machine_frame (cpu : Cpu) (live : cpu.ms = none)
    (target : canonical (cpu.rip + 73#64) = true) :
    sameMachineFrame cpu (fixedDecision cpu) := by
  unfold fixedDecision rejectHeader
  rw [removeHeader_effect _ live, below_effect]
  · simp [sameMachineFrame, Cpu.setReg, Regs.set, Cpu.setRip, Cpu.setFlags, Flags.sub, Flags.fromResult]
  · exact live
  · simpa [Cpu.setReg, Cpu.setRip, BitVec.add_assoc] using target

theorem length_machine_frame (cpu : Cpu) (live : cpu.ms = none)
    (target : canonical (cpu.rip + 67#64) = true) :
    sameMachineFrame cpu (lengthDecision cpu) := by
  unfold lengthDecision rejectLength
  rw [testLength_effect _ live, below_effect]
  · simp [sameMachineFrame, Cpu.setRip, Cpu.setFlags, Flags.sub, Flags.fromResult]
  · exact live
  · simpa [Cpu.setRip, BitVec.add_assoc] using target

set_option maxHeartbeats 2800000 in
theorem preparation_machine_frame (cpu : Cpu) (live : cpu.ms = none) (target : Val)
    (targetAddress : cpu.rip + 0xfffffffffffff8da#64 = target)
    (mapped : canonical target = true) :
    sameMachineFrame cpu (decoderPreparation cpu) := by
  simp [sameMachineFrame, decoderPreparation, advanceInput, shrinkInput, locateOutput,
    storeOutputBase, storeOutputSize, setSourceSpan, setOutputSpan, decoderCall, stackOperand,
    step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.readMem, Cpu.writeMem, Cpu.push, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.addResult, Flags.subResult, Flags.add, Flags.sub, Flags.fromResult, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.writeView, Size.bytes, BitVec.add_assoc, targetAddress, mapped]

set_option maxHeartbeats 1700000 in
theorem restoration_machine_frame (cpu : Cpu) (live : cpu.ms = none)
    (returnValid : canonical (cpu.mem.readSize .q (cpu.regs.rsp + 40#64)) = true) :
    sameMachineFrame cpu (restored cpu) := by
  simp [sameMachineFrame, restored, Snappy.GetUncompressedLength.X86_64.freeFrame,
    Snappy.GetUncompressedLength.X86_64.restoreRBX, Snappy.GetUncompressedLength.X86_64.returnCaller,
    step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.popValue, Flags.addResult, Flags.add, Flags.fromResult,
    Regs.get, Regs.set, Value.writeView, Size.bytes, BitVec.add_assoc, returnValid]

end Snappy.Uncompress.X86_64
