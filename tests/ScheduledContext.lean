import Lean.Compiler.LCNF.Passes
import LeanInLean.ScheduledElimDead
import LeanInLean.ContextRegistration

open Lean Lean.Compiler.LCNF
open LeanInLean.CompilerPlan LeanInLean.ContextGuard

private def observe (decl : Decl .pure) : CompilerM (Decl .pure) := do
  let target := decl.name == `scheduledNatFixture || decl.name == `scheduledConstructorFixture ||
    decl.name == `scheduledArithmeticFixture
  let state : CompilerM.State ← get
  if target then
    let .code body := decl.value | throwError "expected LCNF body in ordinary compilation"
    let some plan := guardedPlan state.lctx body
      | throwError m!"domain={(build body).isSome}, guard={checkContext state.lctx body}: {← ppDecl decl}"
    let expected := plan.output
    let result ← LeanInLean.ScheduledElimDead.run decl
    let .code output := result.value | throwError "missing optimized LCNF body"
    unless output == expected do throwError "scheduled pass did not return its proved plan"
    unless !plan.erase.isEmpty do throwError "fixture did not exercise dead-let removal"
    let after : CompilerM.State ← get
    unless checkContext after.lctx output do
      throwError "the surviving lets do not match the actual post-pass context"
    for erased in plan.erase do
      unless (after.lctx.letDeclsPure[erased.fvarId]?).isNone do
        throwError "a removed let still has a context entry"
    logInfo m!"Scheduled certified Nat: {List.length (bindings body)} input lets, {List.length (bindings output)} retained"
    return result
  if decl.name == `scheduledNotationFixture then
    let .code body := decl.value | throwError "expected source-notation body"
    unless (guardedPlan state.lctx body).isNone do
      throwError "ordinary OfNat notation is outside the early guard's domain"
    let result ← LeanInLean.ScheduledElimDead.run decl
    let .code after := result.value | throwError "missing rejected body"
    unless after == body do throwError "guard rejection modified the source-notation body"
    logInfo "Scheduled OfNat control: rejected without changing the body"
    return result
  LeanInLean.ScheduledElimDead.run decl

@[cpass] meta def installScheduledContextTest : PassInstaller :=
  { phase := .base
    install := fun passes => do
      let installed ← LeanInLean.ScheduledElimDead.installAfterInit.install passes
      let some i := installed.findIdx? (·.name == `leanInLeanCertified)
        | throwError "public installer omitted the certified pass"
      let some previous := installed[i - 1]? | throwError "missing predecessor"
      unless i > 0 && previous.name == `init do
        throwError "the certified pass is not immediately after init"
      return installed.modify i fun p =>
        { Pass.mkPerDeclaration p.name .base observe p.occurrence with
          shouldAlwaysRunCheck := p.shouldAlwaysRunCheck } }

/-- info: Scheduled certified Nat: 5 input lets, 3 retained -/
#guard_msgs in
def scheduledNatFixture : Nat :=
  let _unused := nat_lit 17
  let kept := nat_lit 41
  Nat.succ kept

/-- info: Scheduled certified Nat: 6 input lets, 4 retained -/
#guard_msgs in
def scheduledConstructorFixture : Nat :=
  let start := Nat.zero
  let _unused := Nat.succ start
  Nat.succ (Nat.succ start)

/-- info: Scheduled certified Nat: 13 input lets, 11 retained -/
#guard_msgs in
def scheduledArithmeticFixture : Nat :=
  let a := nat_lit 7
  let b := nat_lit 3
  let _unused := Nat.mul a a
  let product := Nat.mul a b
  let delta := Nat.sub product a
  let quotient := Nat.div delta b
  Nat.mod quotient b

/-- info: 1 -/
#guard_msgs in
#eval scheduledArithmeticFixture

/-- info: 2 -/
#guard_msgs in
#eval scheduledConstructorFixture

/-- info: Scheduled OfNat control: rejected without changing the body -/
#guard_msgs in
def scheduledNotationFixture : Nat :=
  let kept := 41
  Nat.succ kept

/-- info: 42 -/
#guard_msgs in
#eval scheduledNatFixture

/-- info: 42 -/
#guard_msgs in
#eval scheduledNotationFixture

private def checkInvalidContexts : CompilerM Unit := do
  let decl ← mkLetDecl (pu := .pure) `v (mkConst ``Nat) (.lit (.nat 0))
  let body : Code .pure := .let decl (.return decl.fvarId)
  let input : Decl .pure := {
    name := `testInvalidContext, levelParams := [], type := mkConst ``Nat,
    params := #[], value := .code body, inlineAttr? := none }
  let before : CompilerM.State ← get
  unless (guardedPlan before.lctx body).isSome do throwError "exact lookup was rejected"
  let stale := { decl with value := LetValue.const ``Nat.zero [] #[] }
  modifyLCtx fun ctx => ctx.addLetDecl stale
  let mismatch : CompilerM.State ← get
  unless (guardedPlan mismatch.lctx body).isNone do
    throwError "same-value but structurally different declaration was accepted"
  let rejected ← LeanInLean.ScheduledElimDead.run input
  let .code after := rejected.value | throwError "missing rejected body"
  unless after == body && (← findLetDecl? (pu := .pure) decl.fvarId) == some stale do
    throwError "mismatched input changed code or context"
  eraseLetDecl stale
  let missing : CompilerM.State ← get
  unless (guardedPlan missing.lctx body).isNone do throwError "missing context entry was accepted"
  let rejected ← LeanInLean.ScheduledElimDead.run input
  let .code after := rejected.value | throwError "missing rejected body"
  unless after == body && (← findLetDecl? (pu := .pure) decl.fvarId).isNone do
    throwError "missing input changed code or context"

run_meta do
  checkInvalidContexts.run
  logInfo "Scheduled context guards: exact entry accepted; mismatched and missing entries left unchanged"

#print axioms LeanInLean.ContextGuard.guardedPlan_domain
#print axioms LeanInLean.ScheduledElimDead.runWithContext_admitted
#print axioms LeanInLean.ScheduledElimDead.runWithContext_rejected

#print axioms LeanInLean.ContextRegistration.guardedPlan_of_registered_bindings
