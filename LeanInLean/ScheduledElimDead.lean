module

public import Lean.Compiler.LCNF.PassManager
public import LeanInLean.ContextGuard

public section

namespace LeanInLean.ScheduledElimDead

open Lean Lean.Compiler.LCNF
open LeanInLean.CompilerPlan LeanInLean.ContextGuard

/-- Experimental pure pass action. The guard and transformation use the
same context snapshot; a body failing either check is left unchanged. -/
def runWithContext (decl : Decl .pure) (ctx : LCtx) : CompilerM (Decl .pure) :=
  match decl.value with
  | .code body =>
    match guardedPlan ctx body with
    | some plan => do
      modifyLCtx plan.applyContext
      pure { decl with value := .code plan.output }
    | none => pure decl
  | .extern _ => pure decl

theorem runWithContext_admitted (decl : Decl .pure) (body : Code .pure) (ctx : LCtx)
    (plan : Plan) (code : decl.value = .code body)
    (admitted : guardedPlan ctx body = some plan) :
    ContextRealizes ctx body ∧ ContextRealizes (plan.applyContext ctx) plan.output ∧
      runWithContext decl ctx = (do
        modifyLCtx plan.applyContext
        pure { decl with value := .code plan.output }) := by
  obtain ⟨_, before, after⟩ := guardedPlan_sound ctx body plan admitted
  exact ⟨before, after, by simp [runWithContext, code, admitted]⟩

theorem runWithContext_rejected (decl : Decl .pure) (body : Code .pure) (ctx : LCtx)
    (code : decl.value = .code body) (rejected : guardedPlan ctx body = none) :
    runWithContext decl ctx = pure decl := by
  simp [runWithContext, code, rejected]

def run (decl : Decl .pure) : CompilerM (Decl .pure) := do
  let state : CompilerM.State ← get
  runWithContext decl state.lctx

/-- This pass is not installed by the library. The compiler's built-in
schedule is unchanged unless a client explicitly installs it. -/
def pass : Pass :=
  { Pass.mkPerDeclaration `leanInLeanCertified .base run with shouldAlwaysRunCheck := true }

/-- Explicit opt-in installer for the early pure checkpoint. -/
def installAfterInit : PassInstaller :=
  PassInstaller.installAfter .base `init fun _ => pass

/-- Opt in after the compiler's first base simplifier, which can turn
ordinary numeral applications into native literals. No additional
lowering rule or change to the admitted fragment is installed here. -/
def installAfterFirstSimp : PassInstaller :=
  PassInstaller.installAfter .base `simp (fun _ => pass) (occurrence := 0)

/-- Separate opt-in parameterized dispatcher. Existing closed route and
the stock compiler schedule remain unchanged. -/
def runOpenWithContext (decl : Decl .pure) (ctx : LCtx) : CompilerM (Decl .pure) :=
  match decl.value with
  | .code body =>
    match guardedOpenPlan ctx decl.params body with
    | some plan => do
      modifyLCtx plan.applyContext
      pure { decl with value := .code plan.output }
    | none => pure decl
  | .extern _ => pure decl

theorem runOpenWithContext_admitted (decl : Decl .pure) (body : Code .pure)
    (ctx : LCtx) (plan : Plan) (code : decl.value = .code body)
    (admitted : guardedOpenPlan ctx decl.params body = some plan) :
    ParamsRealize (plan.applyContext ctx) decl.params ∧
      ContextRealizes (plan.applyContext ctx) plan.output ∧
      (∀ env, ∃ n, LeanInLean.LCNFBridge.evalNative env body = some n ∧
        LeanInLean.LCNFBridge.evalNative env plan.output = some n) ∧
      runOpenWithContext decl ctx = (do
        modifyLCtx plan.applyContext
        pure { decl with value := .code plan.output }) := by
  obtain ⟨_, _, _, params, lets, preserves⟩ := guardedOpenPlan_sound ctx decl.params body plan admitted
  exact ⟨params, lets, preserves, by simp [runOpenWithContext, code, admitted]⟩

theorem runOpenWithContext_rejected (decl : Decl .pure) (body : Code .pure)
    (ctx : LCtx) (code : decl.value = .code body)
    (rejected : guardedOpenPlan ctx decl.params body = none) :
    runOpenWithContext decl ctx = pure decl := by
  simp [runOpenWithContext, code, rejected]

def runOpen (decl : Decl .pure) : CompilerM (Decl .pure) := do
  let state : CompilerM.State ← get
  runOpenWithContext decl state.lctx

def openPass : Pass :=
  { Pass.mkPerDeclaration `leanInLeanCertifiedOpen .base runOpen with shouldAlwaysRunCheck := true }

def installOpenAfterInit : PassInstaller :=
  PassInstaller.installAfter .base `init fun _ => openPass

end LeanInLean.ScheduledElimDead
