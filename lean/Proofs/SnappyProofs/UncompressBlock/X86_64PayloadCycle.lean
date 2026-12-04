import SnappyProofs.UncompressBlock.X86_64PayloadAdvance

namespace Snappy.UncompressBlock.X86_64

open X86

/-- Execute one nonempty transfer cycle from the length guard back to the
same guard. The destination is a subrange of the caller's output span. -/
theorem replay_payload_cycle {initial : CallState} {current : Cpu} (move : PayloadMove)
    (entry : CallEntry initial) (running : current.ms = none)
    (atGuard : current.rip = initial.cpu.rip + BitVec.ofNat 64 move.guardPC)
    (outside : CellsUnchangedOutsideOutput initial.cpu current)
    (owns : ∀ address, Region current.regs.r11 move.size.bytes address → OutputByte initial.cpu address)
    (ready : ¬ move.skip current)
    (readable : ∀ lane < move.size.bytes,
      move.entrySource initial.cpu (current.regs.get move.src + BitVec.ofNat 64 lane) ∨
        current.regs.get move.src + BitVec.ofNat 64 lane ∈ writesSince initial.cpu current) :
    ∃ final trace, trace.length = 8 ∧ Traced initial.cpu.rip trace current final ∧
      ScopedReads initial.cpu (writesSince initial.cpu current) trace ∧
      metadataTrace initial.cpu trace = [] ∧
      final.rip = current.rip ∧ final.ms = none ∧
      final.regs = move.nextRegs
        { current with regs := current.regs.set .rax (current.mem.readSize move.size (current.regs.get move.src)) } ∧
      final.mem = current.mem.writeSize move.size current.regs.r11
        (current.mem.readSize move.size (current.regs.get move.src)) ∧
      CellsUnchangedOutsideOutput initial.cpu final := by
  have disjoint : ∀ address, OutputByte initial.cpu address → ¬ CodeByte initial.cpu address :=
    fun address write code => entry.outputSeparate address write (.inl code)
  have image := image_kept entry.code outside disjoint
  obtain ⟨guarded, guards, nguards, guardTrace, noGuardRead, pc, regs, mem, live⟩ :=
    replay_payload_guard move entry image running atGuard
  simp only [ready, ite_false] at pc
  obtain ⟨copied, transferred, ntransfer, dataTrace, dataMetadata, readPC, readRegs, readMem, readLive, movementReads⟩ :=
    replay_payload_move move (mem.symm ▸ image) live pc
  have replaced : copied.mem = current.mem.writeSize move.size current.regs.r11
      (current.mem.readSize move.size (current.regs.get move.src)) := by rw [readMem, mem, regs]
  have copiedOutside : CellsUnchangedOutsideOutput initial.cpu copied := by
    exact (preserves_output_limit (value := current.mem.readSize move.size (current.regs.get move.src))
      outside owns).relocate replaced
  obtain ⟨final, advances, nadvance, advanceTrace, noAdvanceRead, finalPC, finalRegs, finalMem, finalLive⟩ :=
    replay_payload_advance move entry (image_kept entry.code copiedOutside disjoint) readLive readPC
  have guardPolicy : ScopedReads initial.cpu (writesSince initial.cpu current) guards := noGuardRead.scopedReads _
  have payloadPolicy : ScopedReads initial.cpu (writesSince initial.cpu current ++ allWrites guards) transferred := by
    apply movementReads
    intro lane inside
    rw [regs]
    exact (readable lane inside).imp_right (fun old => List.mem_append_left _ old)
  have scopedTrace := (guardPolicy.append payloadPolicy).append (noAdvanceRead.scopedReads _)
  refine ⟨final, guards ++ transferred ++ advances, by simp [nguards, ntransfer, nadvance],
    (guardTrace.append dataTrace).append advanceTrace, scopedTrace, ?_, finalPC.trans atGuard.symm, finalLive,
    ?_, finalMem.trans replaced, ?_⟩
  · simp only [metadataTrace_append, noGuardRead.metadata_none, dataMetadata,
      noAdvanceRead.metadata_none, List.nil_append]
  · rw [finalRegs]
    unfold PayloadMove.nextRegs
    rw [readRegs, regs, mem]
  · exact copiedOutside.relocate finalMem

end Snappy.UncompressBlock.X86_64
