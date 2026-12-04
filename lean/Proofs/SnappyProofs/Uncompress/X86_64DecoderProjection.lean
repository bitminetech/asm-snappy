import SnappyProofs.Uncompress.X86_64ReaderPublicEntry
import SnappyProofs.Uncompress.X86_64DecoderResult

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.UncompressBlock.X86_64 (eraseMemory)
open Snappy.GetUncompressedLength.X86_64 (readOtherWord)

set_option maxHeartbeats 1700000 in
theorem erase_reader_decision (cpu : Cpu) (live : cpu.ms = none) :
    eraseMemory (readerDecision cpu) = readerDecision (eraseMemory cpu) := by
  simp [readerDecision, skipOnReaderError, Snappy.GetUncompressedLength.X86_64.testStatus,
    eraseMemory, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Regs.get, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked]
  split <;> first | rfl | split <;> rfl

theorem erase_limits (cpu : Cpu) (live : cpu.ms = none) :
    eraseMemory (limitInputs cpu) =
      { (eraseMemory cpu) with
        rip := cpu.rip + 13#64
        regs := { cpu.regs with
          rax := cpu.mem.readSize .q (cpu.regs.rsp + 16#64)
          rcx := cpu.mem.readSize .q (cpu.regs.rsp + 24#64)
          rdx := cpu.mem.readSize .q cpu.regs.rbx } } := by
  unfold limitInputs
  rw [loadDeclared_effect _ live, loadConsumed_effect, loadCapacity_effect]
  · simp [eraseMemory, Cpu.setReg, Regs.set, Cpu.setRip, BitVec.add_assoc]
  · exact live
  · exact live

set_option maxHeartbeats 1800000 in
theorem erase_fixed_decision (cpu : Cpu) (live : cpu.ms = none) :
    eraseMemory (fixedDecision cpu) = fixedDecision (eraseMemory cpu) := by
  simp [fixedDecision, rejectHeader, removeHeader, eraseMemory, step, Cpu.stopped, live,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Regs.get, Cpu.setFlags,
    Cpu.setReg, Regs.set, Value.writeView, Flags.subResult, Cpu.setRip, Cpu.setRipChecked]
  split <;> first | rfl | split <;> rfl

set_option maxHeartbeats 1800000 in
theorem erase_length_decision (cpu : Cpu) (live : cpu.ms = none) :
    eraseMemory (lengthDecision cpu) = lengthDecision (eraseMemory cpu) := by
  simp [lengthDecision, rejectLength, testLength, eraseMemory, step, Cpu.stopped, live,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked]
  split <;> first | rfl | split <;> rfl

def decoderProjection (cpu : Cpu) (destination pointer count : Val) : Cpu :=
  let registers := { cpu.regs with
    rdx := cpu.regs.rbx + 24#64
    rdi := cpu.regs.rsp
    rsi := cpu.regs.rsp + 16#64
    rsp := cpu.regs.rsp - 8#64 }
  { (eraseMemory cpu) with
    rip := destination
    regs := registers
    flags := Flags.sub .q count cpu.regs.rcx (Flags.add .q pointer cpu.regs.rcx cpu.flags) }

set_option maxHeartbeats 2200000 in
theorem erase_preparation {s : Invocation} {reader : Snappy.ReadLength.X86_64.CallState} {cpu : Cpu} {n used : Nat}
    (entry : Entry s) (ready : GuardReady s reader cpu n used)
    (reference : Snappy.ReadLength.X86_64.callReference (readerStart s) reader) :
    eraseMemory (decoderPreparation cpu) =
      decoderProjection cpu (decoderBase s.place.code) s.place.input.base (inputCount s) := by
  have address : cpu.rip + 0xfffffffffffff8da#64 = decoderBase s.place.code := by
    rw [ready.pc, decoder_enter_address]
  have mapped : canonical (decoderBase s.place.code) = true := by
    simpa using entry.layout.decoderValid.2 0 (by change 0 < 385; decide)
  have input := reader_input_words entry reference
  have pointer : cpu.mem.readSize .q (s.place.slot 8) = s.place.input.base :=
    ready.memory.symm ▸ input.1
  have count : cpu.mem.readSize .q (s.place.slot 16) = inputCount s :=
    ready.memory.symm ▸ input.2
  have frame := ready.stack
  have slot16 : s.place.slot 8 + 8#64 = s.place.slot 16 := slot_add s.place 8 8
  have stays := readOtherWord cpu.mem (value := s.place.input.base + cpu.regs.rcx)
    (stack_word_apart entry (a := 16) (b := 8) (by decide) (by decide) (by decide))
  simp [decoderProjection, decoderPreparation, advanceInput, shrinkInput, locateOutput,
    storeOutputBase, storeOutputSize, setSourceSpan, setOutputSpan, decoderCall, stackOperand,
    step, Cpu.stopped, ready.running, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.readMem, Cpu.writeMem, Cpu.push, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.addResult, Flags.subResult, Regs.get, Regs.set, Ea.addr, Ea.offset, Value.writeView,
    Size.bytes, BitVec.add_assoc, address, mapped, eraseMemory, frame, slot16, pointer, stays, count]

end Snappy.Uncompress.X86_64
