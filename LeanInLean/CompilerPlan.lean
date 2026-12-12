module

public import LeanInLean.LCNFBridge
public import Lean.Compiler.LCNF.LCtx
import all Lean.Compiler.LCNF.LCtx
import all Lean.Expr
import Std.Data.HashMap.Lemmas

@[expose] public section

/-! A pure plan for running the proved fragment optimizer inside CompilerM. -/

namespace LeanInLean.CompilerPlan

open Lean Lean.Compiler.LCNF LeanInLean.LCNFBridge

structure Plan where
  output : Code .pure
  erase : List (LetDecl .pure)

/-- Let declarations in source order on a straight-line body. -/
def bindings : Code .pure → List (LetDecl .pure)
  | .let decl k => decl :: bindings k
  | _ => []

def planFor (input output : Code .pure) : Plan :=
  let kept := (bindings output).map (·.fvarId)
  { output, erase := (bindings input).reverse.filter (fun decl => !kept.contains decl.fvarId) }

/-- The output comes from the total producer. Context edits are computed
separately, in continuation-first order, as in the original pass. -/
def build (input : Code .pure) : Option Plan :=
  (produceAccepted input).map (planFor input)

theorem build_supported (input : Code .pure) (supported : Supported input) :
    ∃ plan, build input = some plan ∧ checkPassResult input plan.output = true := by
  obtain ⟨out, produced, accepted⟩ := produceAccepted_complete input supported
  refine ⟨planFor input out, ?_, accepted⟩
  simp [build, produced]

theorem build_domain (input : Code .pure) :
    (build input).isSome = true ↔ Supported input := by
  rw [← produceAccepted_domain]
  cases h : produceAccepted input <;> simp [build, h]

/-- Bookkeeping does not delete declarations outside the input or keep a
deleted identifier in the output. The order is the reverse input order. -/
theorem erase_spec (input : Code .pure) (plan : Plan) (d : LetDecl .pure)
    (planned : build input = some plan) :
    d ∈ plan.erase ↔ d ∈ bindings input ∧
      ((bindings plan.output).map (·.fvarId)).contains d.fvarId = false := by
  cases produced : produceAccepted input with
  | none => simp [build, produced] at planned
  | some out =>
    simp [build, produced] at planned
    subst plan
    simp [planFor, List.mem_filter]

/-- Apply precisely the continuation-first erasures to the native compiler
local context. This is the state update used by the certified dispatcher. -/
def eraseContext (ctx : LCtx) (erased : List (LetDecl .pure)) : LCtx :=
  erased.foldl LCtx.eraseLetDecl ctx

def Plan.applyContext (plan : Plan) (ctx : LCtx) : LCtx :=
  eraseContext ctx plan.erase

local instance : LawfulBEq FVarId where
  eq_of_beq := by
    intro a b h
    cases a
    cases b
    congr
    exact eq_of_beq h
  rfl := by
    rintro ⟨name⟩
    change (name == name) = true
    exact beq_self_eq_true _

/-- No lookup changes except to remove a listed pure let identifier. -/
theorem eraseContext_lookup (ctx : LCtx) (erased : List (LetDecl .pure)) (id : FVarId) :
    (eraseContext ctx erased).letDeclsPure[id]? =
      if (erased.map (·.fvarId)).contains id then none else ctx.letDeclsPure[id]? := by
  induction erased generalizing ctx with
  | nil => simp [eraseContext]
  | cons d rest ih =>
    rw [show eraseContext ctx (d :: rest) = eraseContext (ctx.eraseLetDecl d) rest by rfl, ih]
    simp only [LCtx.eraseLetDecl, Std.HashMap.getElem?_erase, List.map_cons,
      List.contains_cons]
    by_cases h : id = d.fvarId
    · subst id
      simp
    · have h' : d.fvarId ≠ id := Ne.symm h
      have hfalse : (id == d.fvarId) = false := Bool.eq_false_iff.mpr (fun he => h (eq_of_beq he))
      have hfalse' : (d.fvarId == id) = false := Bool.eq_false_iff.mpr (fun he => h' (eq_of_beq he))
      simp only [hfalse, hfalse', Bool.false_or, Bool.false_eq_true, ite_false]

/-- The remaining five local-context tables are unchanged, not merely
equivalent on the variables of the optimized body. -/
theorem eraseContext_other_tables (ctx : LCtx) (erased : List (LetDecl .pure)) :
    (eraseContext ctx erased).paramsPure = ctx.paramsPure ∧
    (eraseContext ctx erased).paramsImpure = ctx.paramsImpure ∧
    (eraseContext ctx erased).funDeclsPure = ctx.funDeclsPure ∧
    (eraseContext ctx erased).funDeclsImpure = ctx.funDeclsImpure ∧
    (eraseContext ctx erased).letDeclsImpure = ctx.letDeclsImpure := by
  induction erased generalizing ctx with
  | nil => simp [eraseContext]
  | cons d rest ih =>
    simpa [eraseContext, LCtx.eraseLetDecl] using ih (ctx.eraseLetDecl d)

/-- The native lookup effect is exact for an arbitrary incoming context:
only identifiers bound in the input but absent from the output are erased. -/
theorem build_context_lookup (input : Code .pure) (plan : Plan) (ctx : LCtx) (id : FVarId)
    (planned : build input = some plan) :
    (plan.applyContext ctx).letDeclsPure[id]? =
      if ((bindings input).map (·.fvarId)).contains id &&
          !((bindings plan.output).map (·.fvarId)).contains id
      then none else ctx.letDeclsPure[id]? := by
  have ids : id ∈ plan.erase.map (·.fvarId) ↔
      id ∈ (bindings input).map (·.fvarId) ∧
        id ∉ (bindings plan.output).map (·.fvarId) := by
    constructor
    · intro h
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
      obtain ⟨bound, absent⟩ := (erase_spec input plan d planned).mp hd
      exact ⟨List.mem_map_of_mem bound, by simpa only [← List.contains_iff_mem, Bool.not_eq_true] using absent⟩
    · rintro ⟨bound, absent⟩
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp bound
      apply List.mem_map_of_mem
      exact (erase_spec input plan d planned).mpr ⟨hd, by simpa only [← List.contains_iff_mem, Bool.not_eq_true] using absent⟩
  rw [Plan.applyContext, eraseContext_lookup]
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    List.contains_iff_mem, ids]

theorem build_sound (input : Code .pure) (plan : Plan) (env : NativeEnv)
    (planned : build input = some plan) :
    checkPassResult input plan.output = true ∧
      ∃ n, evalNative env input = some n ∧ evalNative env plan.output = some n := by
  have dom : (build input).isSome = true := by simp [planned]
  obtain ⟨p, hp, accepted⟩ := build_supported input ((build_domain input).mp dom)
  have same : p = plan := Option.some.inj (hp.symm.trans planned)
  subst p
  exact ⟨accepted, checkPassResult_native input plan.output env accepted⟩

end LeanInLean.CompilerPlan
