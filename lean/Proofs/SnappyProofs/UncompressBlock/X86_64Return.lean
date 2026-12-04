import SnappyProofs.UncompressBlock.X86_64Tag

namespace Snappy.UncompressBlock.X86_64

open X86

private theorem terminalSites :
    AtEncoding 378 ⟨.ret, 1⟩ ∧ AtEncoding 384 ⟨.ret, 1⟩ ∧
      AtEncoding 379 ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ := by
  decide +kernel

set_option linter.unusedSimpArgs false in
theorem replay_return {initial : CallState} {current : Cpu} {offset : Nat}
    (entry : CallEntry initial) (ending : offset = 378 ∨ offset = 384)
    (atReturn : current.rip = initial.cpu.rip + BitVec.ofNat 64 offset)
    (image : ImageLoaded initial.cpu.rip current.mem)
    (running : current.ms = none) (stack : current.regs.rsp = initial.cpu.regs.rsp)
    (link : current.mem.readSize .q initial.cpu.regs.rsp = callerLink initial.cpu) :
    ∃ returned trace, trace.length = 1 ∧ Traced initial.cpu.rip trace current returned ∧
      (∀ prior, ScopedReads initial.cpu prior trace) ∧ metadataTrace initial.cpu trace = [] ∧
      returned = { current with regs := current.regs.set .rsp (initial.cpu.regs.rsp + 8)
                                rip := callerLink initial.cpu } := by
  have encoded : AtEncoding offset ⟨.ret, 1⟩ := by
    rcases ending with rfl | rfl
    · exact terminalSites.1
    · exact terminalSites.2.1
  have retEffect : step ⟨.ret, 1⟩ current =
      { current with regs := current.regs.set .rsp (initial.cpu.regs.rsp + 8)
                     rip := callerLink initial.cpu } := by
    simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.getReg, Cpu.readMem, Regs.get,
      stack, link, entry.stackReturnCanonical, Cpu.setReg, Value.writeView, Value.trunc_q]
  have live : (step ⟨.ret, 1⟩ current).ms = none := by rw [retEffect]; exact running
  have path := replay_exact_event encoded image atReturn running live
  have classification : dataSite offset = .returnWord := by rcases ending with rfl | rfl <;> rfl
  refine ⟨_, [(exactSite offset).accesses current], rfl, path, ?_, no_metadata_at encoded (by omega) atReturn (by rw [classification]; intro _ h; cases h), retEffect⟩
  intro prior
  rw [encoding_accesses encoded, classification]
  change ScopedReads initial.cpu prior
    [[⟨.fetch, current.rip, (exactSite offset).bytes.length⟩, ⟨.read, current.regs.rsp, 8⟩]]
  apply externalReadGroup
  rw [event_site_at (by omega) atReturn, classification]
  change ∀ lane < 8, StackByte initial.cpu (current.regs.rsp + BitVec.ofNat 64 lane)
  intro lane valid
  exact ⟨lane, valid, by rw [stack]⟩

set_option linter.unusedSimpArgs false in
theorem replay_corrupt {initial : CallState} {current : Cpu}
    (entry : CallEntry initial) (atRefusal : current.rip = initial.cpu.rip + 379)
    (image : ImageLoaded initial.cpu.rip current.mem)
    (running : current.ms = none) (stack : current.regs.rsp = initial.cpu.regs.rsp)
    (link : current.mem.readSize .q initial.cpu.regs.rsp = callerLink initial.cpu) :
    ∃ final trace, trace.length = 2 ∧ Traced initial.cpu.rip trace current final ∧
      (∀ prior, ScopedReads initial.cpu prior trace) ∧ metadataTrace initial.cpu trace = [] ∧
      final.rip = callerLink initial.cpu ∧ final.regs.rax = 2 ∧
      final.regs.rsp = initial.cpu.regs.rsp + 8 ∧ final.mem = current.mem ∧ final.ms = none := by
  let localReturn := step ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ current
  have effect : localReturn = { current with regs := current.regs.set .rax 2
                                             rip := initial.cpu.rip + 384 } := by
    simp [localReturn, step, running, Cpu.stopped, Op.lockIllegal, Operand.isMem, wellFormed2,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView, atRefusal,
      BitVec.add_assoc, show Value.trunc .d 2#64 = 2#64 from rfl]
  have localPC : localReturn.rip = initial.cpu.rip + 384 := by rw [effect]
  have localMem : localReturn.mem = current.mem := by rw [effect]
  have localLive : localReturn.ms = none := by rw [effect]; exact running
  have localStack : localReturn.regs.rsp = initial.cpu.regs.rsp := by rw [effect]; exact stack
  obtain ⟨first, firstLen, status, firstFree⟩ := replay_readfree terminalSites.2.2 image atRefusal running localLive
  obtain ⟨final, second, secondLen, returned, retScope, retMetadata, finalEffect⟩ := replay_return entry (.inr rfl) localPC
    (localMem.symm ▸ image) localLive localStack (localMem.symm ▸ link)
  refine ⟨final, first ++ second, by simp [firstLen, secondLen], status.append returned, ScopedReads.append_any firstFree.scopedReads retScope, by simp [metadataTrace_append, firstFree.metadata_none, retMetadata], ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [finalEffect, effect] <;> first | exact running | rfl


end Snappy.UncompressBlock.X86_64
