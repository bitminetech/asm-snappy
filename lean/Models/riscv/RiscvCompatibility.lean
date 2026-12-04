import Lean

open Lean

/-- Restore ordinary function application for the two-argument Sail assertions
in the pinned sources. Lean 4.36 otherwise parses them as intrinsic assertions. -/
@[builtin_macro Lean.Parser.Term.doAssertion]
def restoreSailAssert : Macro := fun stx => do
  match stx[1] with
  | `($condition:term $message:term) =>
    let target := mkIdentFrom stx `assert
    let expr ← `($target:ident $condition:term $message:term)
    `(doElem| $expr:term)
  | _ => Macro.throwUnsupported

/-- The pinned Sail instruction sum has constructor tags outside the native
backend's supported range. Proofs use the kernel definitions only. Keep
native layout for the extension tag needed by the generated SizeOf instance. -/
initialize
  let compile ← compileDeclsRef.get
  compileDeclsRef.set fun decls opts => do
    unless decls.any (fun n =>
      let name := toString n
      let isModel := name.startsWith "LeanRV64D." || name.startsWith "_private.LeanRV64D."
      let neededRuntime := ["LeanRV64D.extension", "LeanRV64D.exception", "LeanRV64D.Register"].any fun n =>
        (name.splitOn n).length > 1
      let proofOnlyService := [`plat_term_write, `plat_term_read, `load_reservation, `cancel_reservation].contains n
      (isModel && !neededRuntime) || proofOnlyService) do
      compile decls opts
