import Lean.Meta.Basic
import Lean.Meta.AppBuilder
import Lean.Meta.ExprDefEq
import Lean.Util.CollectAxioms

open Lean Meta

private def check (proofModule expectedModule theoremName contract : Name) : MetaM Unit := do
  let env ← getEnv
  let some proofOrigin := env.getModuleIdxFor? theoremName
    | throwError "missing theorem {theoremName}"
  let some expectedOrigin := env.getModuleIdxFor? contract
    | throwError "missing contract {contract}"
  unless env.getModuleIdx? proofModule == some proofOrigin &&
      env.getModuleIdx? expectedModule == some expectedOrigin do
    throwError "unexpected declaration provider"
  let .thmInfo info ← getConstInfo theoremName
    | throwError "{theoremName} must be a theorem"
  let obligation ← mkAppM `SnappyProofs.Equal #[mkConst contract]
  unless info.levelParams.isEmpty do
    throwError "registered Snappy claims must instantiate the target"
  unless ← withTransparency .all <| isDefEq info.type obligation do
    throwError "type of {theoremName} differs from {obligation}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let unexpected := (← Lean.collectAxioms theoremName).filter fun name => !allowed.contains name
  unless unexpected.isEmpty do
    throwError "{theoremName} uses unexpected axioms {unexpected}"

def main (args : List String) : IO Unit := do
  let [proofModule, expectedModule, theoremName, contract] := args.map String.toName
    | throw (IO.userError "usage: CheckEqual PROOF_MODULE EXPECTED_MODULE THEOREM CONTRACT")
  initSearchPath (← findSysroot)
  -- Import kernel declarations without running candidate initializers or
  -- trusting its precomputed axiom certificates.
  let env ← importModules #[{ module := expectedModule }, { module := proofModule }] {} (loadExts := false)
  let _ ← (check proofModule expectedModule theoremName contract).toIO
    { fileName := "CheckEqual", fileMap := default } { env }
  IO.println s!"Checked {theoremName} against {contract}"
