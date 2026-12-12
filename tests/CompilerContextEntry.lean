import Lean.Compiler.LCNF.Passes
import Lean.Compiler.LCNF.ToDecl
import Lean.Compiler.LCNF.Check
import Lean.Compiler.LCNF.ElimDead

open Lean Lean.Compiler.LCNF
open LeanInLean.CompilerPlan

-- Lower these in the probe rather than populating the closed-term cache in
-- advance by compiling them as ordinary declarations.
noncomputable def contextEntryLargeNat : Nat := 18446744073709551617
noncomputable def contextEntrySmallNat : Nat := 17

private def runPurePass (decls : Array (Decl .pure)) (pass : Pass) :
    CompilerM (Array (Decl .pure)) := do
  let out ← withPhase pass.phase do
    Purity.pure.withAssertPurity pass.phase.toPurity fun h => pass.run (h ▸ decls)
  pass.phaseOut.toPurity.withAssertPurity .pure fun h => do
    let out : Array (Decl .pure) := h ▸ out
    withPhase pass.phaseOut do out.forM (·.check)
    return out

private def compareEntries (decl : Decl .pure) : CompilerM Unit :=
  decl.value.forCodeM fun code =>
    code.forM fun
      | .let d _ => do
        unless (← findLetDecl? (pu := .pure) d.fvarId) == some d do
          throwError "native context mismatch at {d.binderName}"
      | _ => pure ()

private def checkFixture (name : Name) (expectExtraction : Bool) : CompilerM Unit := do
  let manager := builtinPassManager
  let purePasses := manager.basePasses ++ manager.monoPasses ++ manager.monoPassesNoLambda
  let deadPasses := manager.impurePasses.filter (·.name == `elimDeadVars)
  unless !purePasses.any (·.name == `elimDeadVars) &&
      deadPasses.size == 1 && deadPasses.all (·.phase == .impure) do
    throwError "unexpected placement for standalone ElimDead"
  let some extraction := manager.monoPassesNoLambda.findIdx? (·.name == `extractClosed)
    | throwError "expected ExtractClosed in the second mono phase"
  let passes := manager.basePasses ++ manager.monoPasses ++
    manager.monoPassesNoLambda.extract 0 extraction
  let base ← toDecl name
  let mono ← passes.foldlM runPurePass #[base]
  let some root := mono.find? (·.name == name) | throwError "missing mono fixture"
  unless mono.size == 1 do throwError "fixture did not remain a singleton"
  compareEntries root
  let .code before := root.value | throwError "expected code before extraction"
  unless (build before).isSome do
    throwError "expected a supported body before closed-term extraction"
  let calls ← IO.mkRef (0 : Nat)
  let results ← withPhase .mono <| root.extractClosedContextProbe mono fun updated => do
    compareEntries updated
    let .code code := updated.value | throwError "expected code after extraction"
    let expected := updated.name ++ (`_closed).appendIndexAfter 0
    unless (bindings code).any (fun d => match d.value with
      | .const name [] args => name == expected && args.isEmpty
      | _ => false) do
      throwError "expected the retained generated nullary global"
    unless (build code).isNone do
      throwError "expected extracted constant to fall outside the certified Nat fragment"
    calls.modify (· + 1)
  unless (← calls.get) == (if expectExtraction then 1 else 0) do
    throwError "unexpected number of calls into pure dead-let elimination"
  unless results.size == (if expectExtraction then 2 else 1) do
    throwError "unexpected number of extracted declarations"
  results.forM compareEntries

run_meta do
  (checkFixture `contextEntryLargeNat true).run
  (checkFixture `contextEntrySmallNat false).run
  logInfo "Compiler context: mono prefix checked; large Nat extraction supplied matching entries and selected fallback; small Nat did not invoke pure ElimDead"

#print axioms LeanInLean.CompilerPlan.unsupported_of_nullary_global
