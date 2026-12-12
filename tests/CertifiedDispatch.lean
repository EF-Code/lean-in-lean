import Lean.Compiler.LCNF.ElimDead

open Lean Lean.Compiler.LCNF
open LeanInLean.LCNFBridge LeanInLean.CompilerPlan

/-- This is an imported theorem about the patched public entry point. -/
example (decl : Decl .pure) (input : Code .pure) (body : decl.value = .code input)
    (supported : Supported input) (env : NativeEnv) :
    ∃ (plan : Plan) (n : Nat), checkPassResult input plan.output = true ∧
      evalNative env input = some n ∧ evalNative env plan.output = some n ∧
      decl.elimDeadVars = (do
        modifyLCtx plan.applyContext
        pure { decl with value := .code plan.output }) :=
  decl.elimDeadVars_preserves_supported input body supported env

example (decl : Decl .pure) (input : Code .pure) (body : decl.value = .code input)
    (supported : Supported input) :
    ∃ plan, build input = some plan ∧
      decl.elimDeadVars = (do
        modifyLCtx plan.applyContext
        pure { decl with value := .code plan.output }) ∧
      ∀ (ctx : LCtx) (id : FVarId),
        (plan.applyContext ctx).letDeclsPure[id]? =
          if ((bindings input).map (·.fvarId)).contains id &&
              !((bindings plan.output).map (·.fvarId)).contains id
          then none else ctx.letDeclsPure[id]? :=
  decl.elimDeadVars_context_supported input body supported

example
    (decl : Decl .pure) (input : Code .pure) (body : decl.value = .code input)
    (supported : Supported input) :
    ∃ (plan : Plan) (ret : LetDecl .pure),
      build input = some plan ∧
      decl.elimDeadVars = (do
        modifyLCtx plan.applyContext
        pure { decl with value := .code plan.output }) ∧
      (bindings plan.output).Sublist
        (bindings input) ∧
      returnTarget input = some ret.fvarId ∧
      returnTarget plan.output = some ret.fvarId ∧
      ∀ ctx : LCtx, ContextRealizes ctx input →
        ContextRealizes (plan.applyContext ctx) plan.output ∧
        (plan.applyContext ctx).letDeclsPure[ret.fvarId]? = some ret :=
  decl.elimDeadVars_coherent_supported input body supported

example (decl : Decl .impure) :
    decl.elimDeadVars = decl.elimDeadVarsFallback := decl.elimDeadVars_impure

example (decl : Decl .pure) (input : Code .pure) (body : decl.value = .code input)
    (unsupported : ¬ Supported input) :
    decl.elimDeadVars = decl.elimDeadVarsFallback :=
  decl.elimDeadVars_unsupported input body unsupported

private def mkFixture (input : Code pu) : Decl pu := {
  name := `dispatchFixture
  levelParams := []
  type := mkConst ``Nat
  params := #[]
  value := .code input
  inlineAttr? := none
}

private def checkLocalContext : CompilerM Unit := do
  let ty := mkConst ``Nat
  let unrelated ← mkLetDecl (pu := .pure) `unrelated ty (.lit (.nat 100))
  let a ← mkLetDecl (pu := .pure) `a ty (.lit (.nat 11))
  let dead ← mkLetDecl (pu := .pure) `dead ty (.lit (.nat 22))
  let alias ← mkLetDecl (pu := .pure) `deadAlias ty (.fvar dead.fvarId #[])
  let untracked : FVarId := ⟨`untracked⟩
  let resultDecl ← mkLetDecl (pu := .pure) `result ty (.fvar a.fvarId #[])
  let input : Code .pure :=
    .let a (.let dead (.let alias (.let resultDecl (.return resultDecl.fvarId))))
  let some plan := build input | throwError "supported fixture did not produce a plan"
  unless plan.erase.map (·.fvarId) == [alias.fvarId, dead.fvarId] do
    throwError "expected only dead declarations in continuation-first order"
  let decl := mkFixture input
  let result ← decl.elimDeadVarsCertified
  let .code output := result.value | throwError "non-code result"
  unless output == plan.output && checkPassResult input output do
    throwError "dispatch returned something other than the checked plan"
  unless (bindings output).map (·.fvarId) == [a.fvarId, resultDecl.fvarId] &&
      returnTarget output == some resultDecl.fvarId do
    throwError "unexpected retained binding order or return target"
  unless (← findLetDecl? (pu := .pure) a.fvarId) == some a &&
      (← findLetDecl? (pu := .pure) resultDecl.fvarId) == some resultDecl &&
      (← findLetDecl? (pu := .pure) unrelated.fvarId) == some unrelated &&
      (← findLetDecl? (pu := .pure) untracked).isNone &&
      (← findLetDecl? (pu := .pure) dead.fvarId).isNone &&
      (← findLetDecl? (pu := .pure) alias.fvarId).isNone do
    throwError "unexpected compiler local context after dispatch"

private def checkFallback : CompilerM Unit := do
  let a ← mkLetDecl (pu := .pure) `outside (mkConst ``Nat) (.lit (.nat 9))
  let input : Code .pure := .return a.fvarId
  unless (build input).isNone do
    throwError "open body unexpectedly admitted to the certified fragment"
  let result ← (mkFixture input).elimDeadVarsCertified
  let .code output := result.value | throwError "fallback did not return code"
  unless output == input && (← findLetDecl? (pu := .pure) a.fvarId).isSome do
    throwError "fallback changed the open body or erased its enclosing binding"

run_meta do
  (checkLocalContext *> checkFallback).run
  logInfo "Certified dispatcher: checked output, exact erasures, preserved context, and open-body fallback"

#print axioms Lean.Compiler.LCNF.Decl.elimDeadVars_accepts_supported
#print axioms Lean.Compiler.LCNF.Decl.elimDeadVars_preserves_supported
#print axioms Lean.Compiler.LCNF.Decl.elimDeadVars_context_supported
#print axioms LeanInLean.CompilerPlan.eraseContext_other_tables
#print axioms Lean.Compiler.LCNF.Decl.elimDeadVars_coherent_supported
