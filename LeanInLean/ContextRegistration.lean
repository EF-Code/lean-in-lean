module

public import LeanInLean.ContextGuard
import all Lean.Compiler.LCNF.LCtx
import all Lean.Expr
import Std.Data.HashMap.Lemmas

public section

namespace LeanInLean.ContextRegistration

open Lean Lean.Compiler.LCNF LeanInLean.CompilerPlan LeanInLean.ContextGuard LeanInLean.LCNFBridge

local instance : DecidableEq FVarId := fun a b =>
  if h : a.name = b.name then isTrue (by cases a; cases b; congr)
  else isFalse (fun e => h (congrArg FVarId.name e))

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

/-- Exact lookup law for the actual pure-let write used by the compiler's
`mkLetDecl`. A write cannot disturb any other pure-let identifier. -/
theorem addLetDecl_lookup (ctx : LCtx) (d : LetDecl .pure) (id : FVarId) :
    (ctx.addLetDecl d).letDeclsPure[id]? =
      if id = d.fvarId then some d else ctx.letDeclsPure[id]? := by
  by_cases h : id = d.fvarId
  · subst id
    simp [LCtx.addLetDecl]
  · have neq : (d.fvarId == id) = false :=
      Bool.eq_false_iff.mpr (fun e => h (eq_of_beq e).symm)
    simp [LCtx.addLetDecl, Std.HashMap.getElem?_insert, h, neq]

/-- One fresh compiler registration supplies the exact context for a new
outer let, provided the existing continuation already has exact entries. -/
theorem realize_added_let (ctx : LCtx) (d : LetDecl .pure) (k : Code .pure)
    (prior : ContextRealizes ctx k)
    (fresh : d.fvarId ∉ (bindings k).map (·.fvarId)) :
    ContextRealizes (ctx.addLetDecl d) (.let d k) := by
  intro b member
  rcases List.mem_cons.mp member with rfl | later
  · simp [addLetDecl_lookup]
  · have other : b.fvarId ≠ d.fvarId := by
      intro same
      exact fresh (same ▸ List.mem_map.mpr ⟨b, later, rfl⟩)
    rw [addLetDecl_lookup, ite_eq_right other]
    exact prior b later

/-- A sequence of native compiler registrations with distinct identifiers
installs every exact declaration, regardless of the initial context. -/
theorem registered_lookup (ds : List (LetDecl .pure)) (ctx : LCtx)
    (unique : (ds.map (·.fvarId)).Nodup) (d : LetDecl .pure) (member : d ∈ ds) :
    (ds.foldl LCtx.addLetDecl ctx).letDeclsPure[d.fvarId]? = some d := by
  induction ds generalizing ctx with
  | nil => simp at member
  | cons head tail ih =>
    have ⟨fresh, tailUnique⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with rfl | later
    · have preserves (start : LCtx) (xs : List (LetDecl .pure))
          (absent : d.fvarId ∉ xs.map (·.fvarId)) :
          (xs.foldl LCtx.addLetDecl start).letDeclsPure[d.fvarId]? =
            start.letDeclsPure[d.fvarId]? := by
        induction xs generalizing start with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.map_cons, List.mem_cons, not_or] at absent
          rw [List.foldl_cons, ih _ absent.2, addLetDecl_lookup, ite_eq_right absent.1]
      rw [List.foldl_cons, preserves _ _ fresh, addLetDecl_lookup, ite_eq_left rfl]
    · exact ih (ctx.addLetDecl head) tailUnique later

private theorem binderIds_eq_map (body : Code .pure) (ids : List FVarId)
    (read : binderIds body = some ids) : ids = (bindings body).map (·.fvarId) := by
  cases body with
  | «let» d k =>
    cases hk : binderIds k with
    | none => simp [binderIds, hk] at read
    | some tail =>
      simp [binderIds, hk] at read
      subst ids
      simp [bindings, binderIds_eq_map k tail hk]
  | «return» id => simpa [binderIds, bindings] using read.symm
  | _ => simp [binderIds] at read
termination_by structural body

private theorem scopeHas_mem (id : FVarId) (ids : List FVarId) :
    scopeHas id ids = true ↔ id ∈ ids := by
  induction ids with
  | nil => simp [scopeHas]
  | cons a as ih =>
    have he : (id.name == a.name) = true ↔ id = a := by
      cases id; cases a; simp
    simp [scopeHas, he, ih]

private theorem unique_nodup (ids : List FVarId) (checked : unique ids = true) :
    ids.Nodup := by
  induction ids with
  | nil => simp
  | cons id tail ih =>
    simp [unique] at checked
    exact List.nodup_cons.mpr
      ⟨fun member => Bool.noConfusion (checked.1.symm.trans ((scopeHas_mem _ _).mpr member)),
        ih checked.2⟩

/-- Every supported body has distinct identifiers. Registering exactly its
bindings through the compiler's native context writes is therefore enough
to enter the certified path, for any initial context. -/
theorem guardedPlan_of_registered_bindings (ctx : LCtx) (body : Code .pure)
    (supported : Supported body) :
    (guardedPlan ((bindings body).foldl LCtx.addLetDecl ctx) body).isSome = true := by
  have distinct : ((bindings body).map (·.fvarId)).Nodup := by
    obtain ⟨expr, decoded⟩ := supported
    cases h : binderIds body with
    | none => simp [decodePair, h] at decoded
    | some ids =>
      rw [← binderIds_eq_map body ids h]
      cases hu : unique ids with
      | false => simp [decodePair, h, hu] at decoded
      | true => exact unique_nodup ids hu
  exact (guardedPlan_domain _ _).mpr ⟨supported, fun d member =>
    registered_lookup _ _ distinct d member⟩

end LeanInLean.ContextRegistration
