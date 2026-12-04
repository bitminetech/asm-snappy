import SnappyProofs.Compress.ARM64Machine
import SnappyProofs.CompressBlock.ARM64WrittenBytes

namespace Snappy.Compress.ARM64

open Arm64
open SnappyProofs.ARM64Memory

def environment (state : State) : State :=
  { state with
    regs := RegFile.empty
    pc := 0#64
    sp := 0#64
    pstate := PState.zero
    mem := Memory.empty
    status := .Running }

structure EnvironmentPreserved (before after : State) : Prop where
  platform : environment after = environment before
  permission : ∀ address, after.mem.perm address = before.mem.perm address

theorem EnvironmentPreserved.trans {left middle right : State}
    (first : EnvironmentPreserved left middle) (thenStep : EnvironmentPreserved middle right) :
    EnvironmentPreserved left right :=
  ⟨thenStep.platform.trans first.platform, fun address =>
    (thenStep.permission address).trans (first.permission address)⟩

theorem EnvironmentPreserved.refl (s : State) : EnvironmentPreserved s s := ⟨rfl, fun _ => rfl⟩



def Ordinary (instruction : Instr) : Bool :=
  match instruction with
  | .stp .. | .ldp .. | .ldr .. | .addSubImm .. | .addSubShift .. |
    .logicalShift .. | .logicalImm .. | .moveWide .. | .bl .. | .b .. | .ret .. | .bCond .. |
    .str .. | .bitfield .. | .condSelect .. => true
  | _ => false

theorem linked_ordinary : ∀ site : Fin Image.arm64Words.length, (decoded site).any Ordinary = true := by
  decide +kernel

private theorem writeSized_perm (m : Memory) (width : MemWidth) (target address word : Addr) :
    (m.writeSized width target word).perm address = m.perm address := by
  cases width <;> simp [Memory.writeSized, Memory.write16, Memory.write32, write8_perm, write64_perm]

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem preserves_environment (base : Addr) (s : State) (instruction : Instr)
    (allowed : Ordinary instruction = true ∨ Snappy.CompressBlock.ARM64.permitted instruction = true) :
    EnvironmentPreserved s ((program base).evalInst instruction s) := by
  cases instruction <;> try (rcases allowed with no | no <;> contradiction)
  all_goals
    constructor
    all_goals
      try intro address
      simp only [Program.evalInst, execInstWithSvc, execLogicalShift, execAddSubShift, execAddSubImm,
        execMoveWide, execLdr, execLdp, execStp, execStr, execLogicalImm, execBitfield, execCondSelect, execDataProc2, execDataProc3, environment, State.advancePC, State.writeReg, State.writeReg64, State.setStatus,
        State.setPC, State.setMem, State.setPState, writeSized_perm]
      repeat' first | rfl | split <;> try simp only [State.writeReg64, State.setPC,
        State.advancePC, State.setMem, writeSized_perm]

theorem WrapperSteps.environment {base : Addr} {s t : State} {steps : Nat} {trace : List Access}
    (run : WrapperSteps base steps trace s t) : EnvironmentPreserved s t := by
  induction run with
  | rest state => exact .refl state
  | take site _ selected _ _ _ ih =>
    have supported := linked_ordinary site
    rw [selected] at supported
    exact (preserves_environment base _ _ (.inl supported)).trans ih

theorem encoder_environment {base : Addr} {start finish : State} {steps : Nat}
    {accesses : List Snappy.CompressBlock.ARM64.Access}
    (run : Snappy.CompressBlock.ARM64.Invocation base start finish steps accesses) :
    EnvironmentPreserved start finish := by
  have platform := congrArg environment run.abi.stable
  exact ⟨platform, run.permissions⟩

end Snappy.Compress.ARM64
