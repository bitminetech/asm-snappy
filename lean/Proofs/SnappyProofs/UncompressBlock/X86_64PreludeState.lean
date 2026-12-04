import SnappyProofs.UncompressBlock.X86_64Prelude

namespace Snappy.UncompressBlock.X86_64

open X86

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
private theorem prelude_regs {initial : Cpu} (running : initial.ms = none) :
    let next := evalPrelude initial
    next.regs.rdx = sourceBase initial ∧
      next.regs.r8 = sourceBase initial + BitVec.ofNat 64 (sourceSize initial) ∧
      next.regs.r9 = outputBase initial ∧
      next.regs.r10 = outputBase initial + BitVec.ofNat 64 (outputSize initial) ∧
      next.regs.r11 = outputBase initial ∧ next.regs.rsp = initial.regs.rsp := by
  simp [evalPrelude, evalPreludePrefix, preludeSites, step, Cpu.stopped, running, Op.lockIllegal,
    Operand.isMem, wellFormed2, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg, Cpu.setReg,
    Cpu.setFlags, Cpu.setRip, Regs.get, Regs.set, Flags.addResult, Ea.addr, Ea.offset, Scale.toVal,
    sourceBase, sourceHeader, sourceSize, outputBase, outputHeader, outputSize]
  exact ⟨BitVec.add_comm _ _, BitVec.add_comm _ _⟩

theorem prelude_initializes_loop {initial : CallState} (entry : CallEntry initial) :
    LoopEntry initial.cpu (evalPrelude initial.cpu) 0 ByteArray.empty := by
  obtain ⟨live, memory, pc⟩ := prelude_view entry.running
  obtain ⟨src, srcEnd, dst, dstEnd, written, stack⟩ := prelude_regs entry.running
  refine ⟨pc, live, Nat.zero_le _, Nat.zero_le _, ?_, srcEnd, dst, dstEnd, ?_, ?_, ?_, stack, InitializedOutput.empty _ _⟩
  · simpa using src
  · simpa using written
  · exact fun index impossible => False.elim (Nat.not_lt_zero index impossible)
  · exact CellsUnchangedOutsideOutput.of_memory memory


end Snappy.UncompressBlock.X86_64
