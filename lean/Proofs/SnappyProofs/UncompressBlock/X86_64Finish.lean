import SnappyProofs.UncompressBlock.X86_64Return

namespace Snappy.UncompressBlock.X86_64

open X86

private def outputCompare : Instr := ⟨.bin .cmp .q (.reg .r11) (.reg .r10), 3⟩
private def incomplete : Instr := ⟨.jcc .ne 3, 2⟩
private def success : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

private theorem finalSites :
    AtEncoding 371 outputCompare ∧ AtEncoding 374 incomplete ∧ AtEncoding 376 success := by
  decide +kernel

theorem replay_check_output {initial : CallState} {current : Cpu}
    (entry : CallEntry initial) (atEnd : current.rip = initial.cpu.rip + 371)
    (image : ImageLoaded initial.cpu.rip current.mem) (running : current.ms = none) :
    ∃ final trace, trace.length = 2 ∧ Traced initial.cpu.rip trace current final ∧ ReadFree trace ∧
      final.rip = initial.cpu.rip + (if current.regs.r11 = current.regs.r10 then 376#64 else 379#64) ∧
      final.regs = current.regs ∧ final.mem = current.mem ∧ final.ms = none := by
  let compared := step outputCompare current
  have cmp : compared =
      { current with flags := Flags.sub .q current.regs.r11 current.regs.r10 current.flags
                     rip := current.rip + 3 } :=
    compare_q current .r11 .r10 3 running
  have pc : compared.rip = initial.cpu.rip + 374 := by
    rw [cmp]
    change current.rip + 3#64 = _
    rw [atEnd, BitVec.add_assoc]
    rfl
  have zf : compared.flags.zf = decide (current.regs.r11 = current.regs.r10) := by
    rw [cmp]
    exact compare_zero _ _ _
  have mem : compared.mem = current.mem := by rw [cmp]
  have flags : compared.ms = none := by rw [cmp]; exact running
  have valid : canonical (compared.rip + 2#64 + 3#64) = true := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    exact code_address entry (show 379 < 385 by decide)
  let final := step incomplete compared
  have effect := branch compared .ne 3 2 flags valid
  change final = _ at effect
  have finalPC : final.rip = initial.cpu.rip + (if current.regs.r11 = current.regs.r10 then 376#64 else 379#64) := by
    rw [effect]
    by_cases full : current.regs.r11 = current.regs.r10 <;> simp [Cc.eval, zf, pc, full, BitVec.add_assoc]
  have finalLive : final.ms = none := by rw [effect]; exact flags
  obtain ⟨a, aLen, compareTrace, aFree⟩ := replay_readfree finalSites.1 image atEnd running flags
  obtain ⟨b, bLen, branchTrace, bFree⟩ := replay_readfree finalSites.2.1 (mem.symm ▸ image) pc flags finalLive
  exact ⟨final, a ++ b, by simp [aLen, bLen], compareTrace.append branchTrace, aFree.append bFree, finalPC,
    by rw [effect, cmp], by rw [effect, cmp], finalLive⟩

set_option linter.unusedSimpArgs false in
theorem replay_ok {initial : CallState} {current : Cpu}
    (entry : CallEntry initial) (atSuccess : current.rip = initial.cpu.rip + 376)
    (image : ImageLoaded initial.cpu.rip current.mem)
    (running : current.ms = none) (stack : current.regs.rsp = initial.cpu.regs.rsp)
    (link : current.mem.readSize .q initial.cpu.regs.rsp = callerLink initial.cpu) :
    ∃ final trace, trace.length = 2 ∧ Traced initial.cpu.rip trace current final ∧
      (∀ prior, ScopedReads initial.cpu prior trace) ∧ metadataTrace initial.cpu trace = [] ∧
      final.rip = callerLink initial.cpu ∧ final.regs.rax = 0 ∧
      final.regs.rsp = initial.cpu.regs.rsp + 8 ∧ final.mem = current.mem ∧ final.ms = none ∧
        final.regs.r9 = current.regs.r9 ∧ final.regs.r10 = current.regs.r10 := by
  let zeroed := step success current
  have effects : zeroed.regs = current.regs.set .rax 0 ∧ zeroed.rip = initial.cpu.rip + 378 ∧
      zeroed.mem = current.mem ∧ zeroed.ms = none := by
    simp [zeroed, success, step, Cpu.stopped, running, Op.lockIllegal, Operand.isMem, wellFormed2,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Value.writeView, Value.trunc, Regs.get, atSuccess, BitVec.add_assoc]
  have newStack : zeroed.regs.rsp = initial.cpu.regs.rsp := by rw [effects.1]; exact stack
  obtain ⟨a, aLen, setStatus, firstFree⟩ := replay_readfree finalSites.2.2 image atSuccess running effects.2.2.2
  obtain ⟨final, b, bLen, returned, retScope, retMetadata, effect⟩ := replay_return entry (.inl rfl) effects.2.1
    (effects.2.2.1.symm ▸ image) effects.2.2.2 newStack (effects.2.2.1.symm ▸ link)
  refine ⟨final, a ++ b, by simp [aLen, bLen], setStatus.append returned, ScopedReads.append_any firstFree.scopedReads retScope, by simp [metadataTrace_append, firstFree.metadata_none, retMetadata], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [effect]
  · change (zeroed.regs.set .rsp (initial.cpu.regs.rsp + 8)).rax = 0
    rw [effects.1]
    rfl
  · rfl
  · exact effects.2.2.1
  · exact effects.2.2.2
  · rw [effects.1]; rfl
  · rw [effects.1]; rfl


end Snappy.UncompressBlock.X86_64
