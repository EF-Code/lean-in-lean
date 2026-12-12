import Lean.Compiler.LCNF.Passes
import LeanInLean.ScheduledElimDead

open Lean Lean.Compiler.LCNF
open LeanInLean.CompilerPlan LeanInLean.ContextGuard LeanInLean.LCNFBridge

private def expected (decl : Name) : Option Nat :=
  if decl == `ordinaryPostSimpNumeral then some 42
  else if decl == `overloadedPostSimpNumeral then some 74
  else none

private def observeRejected (stage : Name) (expectedLets : Nat)
    (decl : Decl .pure) : CompilerM (Decl .pure) := do
  unless (expected decl.name).isSome do return decl
  let .code body := decl.value | throwError "expected an ordinary source body"
  let state : CompilerM.State ← get
  unless (guardedPlan state.lctx body).isNone do
    throwError "numeral unexpectedly entered before the simplifier"
  if decl.name == `ordinaryPostSimpNumeral then
    unless (bindings body).length == expectedLets do
      throwError "unexpected pre-simplifier LCNF size"
    logInfo m!"{stage}: {expectedLets} lets, rejected"
  return decl

private def observeAccepted (decl : Decl .pure) : CompilerM (Decl .pure) := do
  let some value := expected decl.name | return ← LeanInLean.ScheduledElimDead.run decl
  let state : CompilerM.State ← get
  let .code body := decl.value | throwError "expected source definition LCNF"
  let some plan := guardedPlan state.lctx body
    | throwError m!"post-simplifier numeral was not admitted: {← ppDecl decl}"
  unless plan.erase.isEmpty && (bindings body).length == 1 &&
      evalNative (fun _ => 0) body == some value do
    throwError m!"post-simplifier body was not the expected identity case: {← ppDecl decl}"
  let result ← LeanInLean.ScheduledElimDead.run decl
  let .code optimized := result.value | throwError "missing post-simplifier result"
  unless optimized == plan.output && optimized == body do
    throwError "scheduled post-simplifier result was not the certified identity"
  logInfo m!"simp #0: 1 let, certified identity, value {value}"
  return result

@[cpass] meta def observeAfterInitNumeral : PassInstaller :=
  PassInstaller.installAfter .base `init fun _ =>
    Pass.mkPerDeclaration `observeInitNumeral .base (observeRejected `init 9)

@[cpass] meta def observeAfterPullInstancesNumeral : PassInstaller :=
  PassInstaller.installAfter .base `pullInstances fun _ =>
    Pass.mkPerDeclaration `observePullInstancesNumeral .base (observeRejected `pullInstances 9)

@[cpass] meta def observeAfterCseNumeral : PassInstaller :=
  PassInstaller.installAfter .base `cse (fun _ =>
    Pass.mkPerDeclaration `observeCseNumeral .base (observeRejected `cse 9)) (occurrence := 0)

@[cpass] meta def installObservedAfterFirstSimp : PassInstaller where
  phase := .base
  install := fun passes => do
    let after ← LeanInLean.ScheduledElimDead.installAfterFirstSimp.install passes
    let some i := after.findIdx? (·.name == `leanInLeanCertified)
      | throwError "public installer omitted the certified pass"
    let some previous := after[i - 1]? | throwError "missing predecessor"
    unless i > 0 && previous.name == `simp && previous.occurrence == 0 do
      throwError "public installer did not place the pass after base simp occurrence 0"
    return after.modify i fun p =>
      { Pass.mkPerDeclaration p.name .base observeAccepted p.occurrence with
        shouldAlwaysRunCheck := p.shouldAlwaysRunCheck }

/--
info: init: 9 lets, rejected
---
info: pullInstances: 9 lets, rejected
---
info: cse: 9 lets, rejected
---
info: simp #0: 1 let, certified identity, value 42
-/
#guard_msgs in
def ordinaryPostSimpNumeral : Nat :=
  let _unused := 17
  let kept := 41
  Nat.succ kept

section
local instance (priority := 2000) overrideFortyOne : OfNat Nat 41 := ⟨nat_lit 73⟩

/-- info: simp #0: 1 let, certified identity, value 74 -/
#guard_msgs in
def overloadedPostSimpNumeral : Nat := Nat.succ 41

end

/-- info: 42 -/
#guard_msgs in
#eval ordinaryPostSimpNumeral

/-- info: 74 -/
#guard_msgs in
#eval overloadedPostSimpNumeral

#print axioms LeanInLean.CompilerPlan.build_literal_normal_form
#print axioms LeanInLean.ContextGuard.guarded_literal_normal_form
