import SnappyProofs.Uncompress.X86_64Finish
import SnappyProofs.Uncompress.X86_64GuardReplay

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.GetUncompressedLength.X86_64
  (freeFrame restoreRBX returnCaller freeFrame_effect restoreRBX_effect)

def restoreTrace (base stack : Val) : List (List Access) :=
  [[⟨.fetch, base + 137#64, 4⟩],
   [⟨.fetch, base + 141#64, 1⟩, ⟨.read, stack + 32#64, 8⟩],
   [⟨.fetch, base + 142#64, 1⟩, ⟨.read, stack + 40#64, 8⟩]]

set_option maxHeartbeats 1700000 in
theorem replay_restore {base : Val} {cpu : Cpu} (live : cpu.ms = none)
    (pc : cpu.rip = base + 137#64) (image : ImageLoaded base cpu.mem)
    (returnValid : canonical (cpu.mem.readSize .q (cpu.regs.rsp + 40#64)) = true) :
    Path base (restoreTrace base cpu.regs.rsp) cpu (restored cpu) := by
  let released := step freeFrame cpu
  let popped := step restoreRBX released
  have free := freeFrame_effect cpu live
  have releasePc : released.rip = base + 141#64 := by
    unfold released
    rw [free]
    change cpu.rip + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have releaseStack : released.regs.rsp = cpu.regs.rsp + 32#64 := by
    unfold released
    rw [free]
    rfl
  have releaseMem : released.mem = cpu.mem := by unfold released; rw [free]; rfl
  have releaseLive : released.ms = none := by unfold released; rw [free]; exact live
  have pop := restoreRBX_effect released releaseLive
  have popPc : popped.rip = base + 142#64 := by
    unfold popped
    rw [pop]
    change released.rip + 1#64 = _
    rw [releasePc, BitVec.add_assoc]
    rfl
  have popStack : popped.regs.rsp = cpu.regs.rsp + 40#64 := by
    unfold popped
    rw [pop]
    change released.regs.rsp + 8#64 = _
    rw [releaseStack, BitVec.add_assoc]
    rfl
  have popMem : popped.mem = cpu.mem := by unfold popped; rw [pop]; exact releaseMem
  have popLive : popped.ms = none := by unfold popped; rw [pop]; exact releaseLive
  have releaseObs : observes freeFrame freeFrame.len cpu = [⟨.fetch, base + 137#64, 4⟩] := by
    simp [observes, Snappy.GetUncompressedLength.X86_64.observes,
      Snappy.ReadLength.X86_64.instrAccesses, freeFrame, pc]
  have popObs : observes restoreRBX restoreRBX.len released =
      [⟨.fetch, base + 141#64, 1⟩, ⟨.read, cpu.regs.rsp + 32#64, 8⟩] := by
    simp [observes, Snappy.GetUncompressedLength.X86_64.observes,
      Snappy.ReadLength.X86_64.instrAccesses, restoreRBX, releasePc, releaseStack]
  have returnObs : observes returnCaller returnCaller.len popped =
      [⟨.fetch, base + 142#64, 1⟩, ⟨.read, cpu.regs.rsp + 40#64, 8⟩] := by
    simp [observes, Snappy.GetUncompressedLength.X86_64.observes,
      Snappy.ReadLength.X86_64.instrAccesses, returnCaller, popPc, popStack]
  have first := retireAt checked_finish.2.2.2.2.2.1 image pc live releaseLive
    (rfl : step freeFrame cpu = released)
  have second := retireAt checked_finish.2.2.2.2.2.2.1 (releaseMem.symm ▸ image) releasePc releaseLive popLive
    (rfl : step restoreRBX released = popped)
  have last := retireAt checked_finish.2.2.2.2.2.2.2 (popMem.symm ▸ image) popPc popLive
    (restoration_effect cpu live returnValid).1 (rfl : step returnCaller popped = restored cpu)
  rw [releaseObs] at first
  rw [popObs] at second
  rw [returnObs] at last
  exact .step first (.step second (.step last (.done _)))

private theorem one_truncated : Value.trunc Size.d 1#64 = 1#64 := by decide +kernel

private theorem status_effect (cpu : Cpu) (live : cpu.ms = none) :
    step tooSmallStatus cpu = (cpu.setReg .d .rax 1#64).setRip (cpu.rip + 5#64) := by
  simp [tooSmallStatus, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, one_truncated]

theorem replay_short_status {base : Val} {cpu : Cpu} (live : cpu.ms = none)
    (pc : cpu.rip = base + 132#64) (image : ImageLoaded base cpu.mem) :
    let next := step tooSmallStatus cpu
    Path base [[⟨.fetch, base + 132#64, 5⟩]] cpu next ∧ next.ms = none ∧ next.rip = base + 137#64 ∧
      next.regs.rsp = cpu.regs.rsp ∧ next.regs.rax = 1#64 ∧ next.mem = cpu.mem := by
  have state := status_effect cpu live
  have event : observes tooSmallStatus tooSmallStatus.len cpu = [⟨.fetch, base + 132#64, 5⟩] := by
    simp [observes, Snappy.GetUncompressedLength.X86_64.observes, Snappy.ReadLength.X86_64.instrAccesses,
      tooSmallStatus, pc]
  have nextLive : (step tooSmallStatus cpu).ms = none := by rw [state]; exact live
  have next := retireAt checked_control.2.2.2.2.2.2.2.2.2.2.2 image pc live nextLive
    (rfl : step tooSmallStatus cpu = step tooSmallStatus cpu)
  rw [event] at next
  refine ⟨.step next (.done _), nextLive, ?_, ?_, ?_, ?_⟩ <;>
    simp [state, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView, pc, BitVec.add_assoc, one_truncated]

end Snappy.Uncompress.X86_64
