import SnappyProofs.FrameCompress.ARM64Machine
import SnappyProofs.FrameCompress.ARM64Expected

namespace Snappy.FrameCompress.ARM64

open Arm64

private def wrapperOp : Instr → Bool
  | .ldr .. | .ldp .. | .str .. | .stp .. | .moveWide .. | .bitfield .. |
    .logicalImm .. | .logicalShift .. | .addSubImm .. | .addSubShift .. |
    .condSelect .. | .b .. | .bCond .. | .cbz .. | .bl .. | .ret .. => true
  | _ => false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem wrapper_opcodes : ∀ i : Fin Image.arm64Words.length,
    (decoded i).any wrapperOp = true := by decide +kernel

private theorem op_runtime (base : Addr) (s : State) (op : Instr) (allowed : wrapperOp op = true) :
    stableRuntime ((program base).evalInst op s) = stableRuntime s := by
  cases op <;> try contradiction
  case ldr w size signed rt mode =>
    simp only [Program.evalInst, execInstWithSvc, execLdr]
    split
    · rfl
    · split
      · rfl
      · split <;> simp only [State.advancePC, State.writeReg, stableRuntime] <;> first | rfl | (cases rt <;> rfl)
  case ldp w signed first second mode =>
    cases signed <;> cases w <;> simp only [Program.evalInst, execInstWithSvc, execLdp,
      Bool.false_eq_true, ite_false, ite_true]
    all_goals
      split
      · rfl
      · split
        · rfl
        · split <;> first | rfl | (cases first <;> cases second <;> rfl)
  case str size rt mode =>
    simp only [Program.evalInst, execInstWithSvc, execStr]
    split
    · rfl
    · split
      · rfl
      · split <;> first | rfl | (rename_i reg _ _; cases reg <;> rfl)
  case stp w first second mode =>
    cases w <;> simp only [Program.evalInst, execInstWithSvc, execStp]
    all_goals
      split
      · rfl
      · split
        · rfl
        · split <;> first | rfl | (rename_i reg _ _; cases reg <;> rfl)
  all_goals
    simp only [Program.evalInst, execInstWithSvc, execAddSubImm, execAddSubShift,
      execLogicalImm, execLogicalShift, execMoveWide, execBitfield, execCondSelect, State.writeReg]
    first | rfl | (split <;> first | rfl | (split <;> rfl)) | (rename_i r; cases r <;> rfl)

theorem LocalPath.runtime {base : Addr} {steps : Nat} {trace : List Snappy.UncompressBlock.ARM64.Access}
    {before after : State} (path : LocalPath base steps trace before after) :
    stableRuntime after = stableRuntime before := by
  induction path with
  | done => rfl
  | @next before after n trace op index _ ins _ _ _ rest =>
    have safe := wrapper_opcodes index
    rw [ins] at safe
    exact rest.trans (op_runtime base before op safe)

theorem MachinePath.runtime {base : Addr} {count : Nat} {trace : List Snappy.UncompressBlock.ARM64.Access}
    {before after : State} (run : MachinePath base count trace before after) :
    stableRuntime after = stableRuntime before := by
  induction run with
  | wrapper path => exact path.runtime
  | checksum _ _ result =>
    have stable := congrArg stableRuntime result.frame
    exact stable
  | block result =>
    have stable := congrArg stableRuntime result.runs.abi.stable
    exact stable
  | append _ _ first second => exact second.trans first

end Snappy.FrameCompress.ARM64
