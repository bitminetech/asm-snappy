import SnappyProofs.UncompressBlock.ARM64Replay

namespace Snappy.UncompressBlock.ARM64

open Arm64

def returnIndex (ok : Bool) : Nat := if ok then 91 else 93
def returnStatus (ok : Bool) : BitVec 16 := if ok then 0 else 2

private def setStatusInstruction (ok : Bool) : Instr :=
  .moveWide .W64 .MOVZ (.gpr 0) (returnStatus ok) 0

private def returnInstruction : Instr := .ret (.gpr 30)

private theorem return_decode (ok : Bool) :
    decoded (returnIndex ok) = some (setStatusInstruction ok) ∧
    decoded (returnIndex ok + 1) = some returnInstruction := by
  cases ok <;> decide +kernel

private theorem return_index_valid (ok : Bool) :
    returnIndex ok < Image.arm64Words.length ∧ returnIndex ok + 1 < Image.arm64Words.length := by
  cases ok <;> decide +kernel

private theorem return_address_next (base : Address) (ok : Bool) :
    base + BitVec.ofNat 64 (4 * returnIndex ok) + 4#64 =
      base + BitVec.ofNat 64 (4 * (returnIndex ok + 1)) := by
  cases ok <;> simp [returnIndex, BitVec.add_assoc]

def returnState (initial : State) (ok : Bool) : State :=
  { initial with
    regs := initial.regs.write 0 (BitVec.zeroExtend 64 (returnStatus ok))
    pc := initial.readReg64 (.gpr 30) }

set_option linter.unusedSimpArgs false in
/-- Both exits fetch the actual return sequence, preserve the current memory and
SP, and write the appropriate status before returning through the caller link. -/
theorem replay_return {base : Address} {initial : State} (ok : Bool)
    (running : initial.status = .Running) (loaded : ImageLoaded base initial.mem)
    (pc : initial.pc = base + BitVec.ofNat 64 (4 * returnIndex ok)) :
    ∃ trace, TracedSteps base 2 trace initial (returnState initial ok) := by
  let beforeRet := (program base).evalInst (setStatusInstruction ok) initial
  have beforeMem : beforeRet.mem = initial.mem := rfl
  have beforeLive : beforeRet.status = .Running := running
  have beforePC : beforeRet.pc = base + BitVec.ofNat 64 (4 * (returnIndex ok + 1)) := by
    change initial.pc + 4#64 = _
    rw [pc, return_address_next]
  have firstFetch : (program base).fetchMem initial.mem initial.pc = some (setStatusInstruction ok) := by
    rw [pc, fetch_word loaded (return_index_valid ok).1]
    exact (return_decode ok).1
  have secondLoaded : ImageLoaded base beforeRet.mem := beforeMem.symm ▸ loaded
  have secondFetch : (program base).fetchMem beforeRet.mem beforeRet.pc = some returnInstruction := by
    rw [beforePC, fetch_word secondLoaded (return_index_valid ok).2]
    exact (return_decode ok).2
  have final : (program base).evalInst returnInstruction beforeRet = returnState initial ok := by
    simp [beforeRet, program, Program.evalInst, execInstWithSvc, setStatusInstruction, returnInstruction,
      returnState, State.advancePC, State.setPC, State.readReg64, State.writeReg, State.writeReg64,
      RegFile.read, RegFile.write]
  refine ⟨instructionAccess initial (setStatusInstruction ok) ++
    (instructionAccess beforeRet returnInstruction ++ []), ?_⟩
  rw [← final]
  exact .step ⟨returnIndex ok, (return_index_valid ok).1, pc, (return_decode ok).1⟩ running firstFetch (.step ⟨returnIndex ok + 1, (return_index_valid ok).2, beforePC, (return_decode ok).2⟩ beforeLive secondFetch (.done _))

end Snappy.UncompressBlock.ARM64
