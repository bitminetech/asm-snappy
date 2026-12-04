import SnappyProofs.FrameUncompress.ARM64Image
import SnappyProofs.ARM64Memory

namespace Snappy.FrameUncompress.ARM64

open Arm64 SnappyProofs.ARM64Memory

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def scalar : Instr → Bool
  | .ldr .. | .str .. | .ldp .. | .stp .. | .adr .. | .addSubImm .. | .logicalImm .. | .moveWide ..
  | .bitfield .. | .extr .. | .logicalShift .. | .addSubShift .. | .condSelect ..
  | .dataProc2 _ .LSLV .. | .dataProc2 _ .LSRV .. | .dataProc2 _ .ASRV .. | .dataProc2 _ .RORV ..
  | .b .. | .bl .. | .bCond .. | .ret .. | .cbz .. | .tbz .. | .nop => true
  | _ => false

private def environment (state : State) : State :=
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

theorem EnvironmentPreserved.trans {a b c : State}
    (first : EnvironmentPreserved a b) (second : EnvironmentPreserved b c) : EnvironmentPreserved a c :=
  ⟨second.platform.trans first.platform, fun address => (second.permission address).trans (first.permission address)⟩

theorem EnvironmentPreserved.refl (s : State) : EnvironmentPreserved s s := ⟨rfl, fun _ => rfl⟩

theorem EnvironmentPreserved.traceEq {a b : State} (h : EnvironmentPreserved a b) : b.trace = a.trace := by
  have same := congrArg State.trace h.platform
  exact same

theorem EnvironmentPreserved.filesystemEq {a b : State} (h : EnvironmentPreserved a b) : b.fs = a.fs := by
  have same := congrArg State.fs h.platform
  exact same

theorem EnvironmentPreserved.oracleEq {a b : State} (h : EnvironmentPreserved a b) : b.oracleIdx = a.oracleIdx := by
  have same := congrArg State.oracleIdx h.platform
  exact same

private theorem writeSizedPerm (mem : Memory) (width : MemWidth) (target address word : Addr) :
    (mem.writeSized width target word).perm address = mem.perm address := by
  cases width <;> simp [Memory.writeSized, Memory.write16, Memory.write32, write8_perm, write64_perm]

set_option linter.unusedSimpArgs false in
theorem scalarEnvironment (base : Addr) (s : State) (instruction : Instr) (allowed : scalar instruction = true) :
    EnvironmentPreserved s ((program base).evalInst instruction s) := by
  cases instruction <;> try contradiction
  all_goals
    constructor
    all_goals
      try intro address
      simp only [Program.evalInst, execInstWithSvc, execLogicalShift, execAddSubShift, execAddSubImm,
        execMoveWide, execLdr, execLdp, execStp, execStr, execLogicalImm, execBitfield, execCondSelect, execDataProc2,
        environment, State.advancePC, State.writeReg, State.writeReg64, State.setStatus,
        State.setPC, State.setMem, State.setPState, writeSizedPerm]
      repeat' first | rfl | split <;> try simp only [State.writeReg64, State.setPC,
        State.advancePC, State.setMem, writeSizedPerm]

end Snappy.FrameUncompress.ARM64
