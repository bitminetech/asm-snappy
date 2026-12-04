import SnappyProofs.UncompressBlock.X86_64PayloadGuard

namespace Snappy.UncompressBlock.X86_64

open X86

private def literalLoopBack : Instr := ⟨.jmp (.rel (-166)), 5⟩

private theorem exitEncoding : AtEncoding 184 literalLoopBack := by
  decide +kernel

set_option linter.unusedSimpArgs false in
private theorem jump_back (state : Cpu) (running : state.ms = none)
    (target : canonical (state.rip + 5#64 + (-166 : Val)) = true) :
    step literalLoopBack state = { state with rip := state.rip + 5#64 + (-166 : Val) } := by
  simp only [literalLoopBack, step, Cpu.stopped, running, Op.lockIllegal, Op.anyLocked, Bool.false_and, Cpu.setRipChecked, Cpu.setRip, target,
    Option.isSome_none, Bool.false_eq_true, ite_false, ite_true]

theorem replay_literal_payload_exit {initial : CallState} {current : Cpu}
    (entry : CallEntry initial) (image : ImageLoaded initial.cpu.rip current.mem)
    (running : current.ms = none) (atJump : current.rip = initial.cpu.rip + 184#64) :
    ∃ final trace, trace.length = 1 ∧ Traced initial.cpu.rip trace current final ∧ ReadFree trace ∧
      final = { current with rip := initial.cpu.rip + 23#64 } := by
  have targetPC : current.rip + 5#64 + (-166 : Val) = initial.cpu.rip + 23#64 := by
    rw [atJump, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have target : canonical (current.rip + 5#64 + (-166 : Val)) = true := by
    rw [targetPC]
    exact code_address entry (show 23 < 385 by decide)
  let final := step literalLoopBack current
  have effect := jump_back current running target
  rw [targetPC] at effect
  have live : final.ms = none := by
    change (step literalLoopBack current).ms = none
    rw [effect]
    exact running
  obtain ⟨trace, count, replay, free⟩ := replay_readfree exitEncoding image atJump running live
  exact ⟨final, trace, count, replay, free, effect⟩

end Snappy.UncompressBlock.X86_64
