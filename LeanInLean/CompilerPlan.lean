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

/-- The terminal variable of a straight-line native body. -/
def returnTarget : Code .pure → Option FVarId
  | .let _ k => returnTarget k
  | .return id => some id
  | _ => none

private theorem decodeCode_binding_admitted (code : Code .pure) (names scope : List FVarId)
    (expr : LeanInLean.DeadLet.Expr) (decoded : decodeCode names scope code = some expr)
    (d : LetDecl .pure) (member : d ∈ bindings code) :
    isNatType d.type = true ∧ (classify d.value).isSome = true := by
  cases code with
  | «let» head k =>
    cases gate : (!isNatType head.type || scopeHas head.fvarId scope) with
    | true => simp [decodeCode, gate] at decoded
    | false =>
      cases pos : position head.fvarId names with
      | none => simp [decodeCode, gate, pos] at decoded
      | some index =>
        cases rhs : decodeValue names scope head.value with
        | none => simp [decodeCode, gate, pos, rhs] at decoded
        | some value =>
          cases tail : decodeCode names (head.fvarId :: scope) k with
          | none => simp [decodeCode, gate, pos, rhs, tail] at decoded
          | some body =>
            rcases List.mem_cons.mp member with rfl | h
            · have typed : isNatType d.type = true := by
                cases t : isNatType d.type <;> simp_all
              refine ⟨typed, ?_⟩
              cases c : classify d.value with
              | none => simp [decodeValue, c] at rhs
              | some _ => rfl
            · exact decodeCode_binding_admitted k names (head.fvarId :: scope) body tail d h
  | _ => simp [bindings] at member
termination_by structural code

/-- Every declaration in a supported body has the admitted Nat type and
syntactically recognized right-hand side. -/
theorem supported_binding_admitted (code : Code .pure) (supported : Supported code)
    (d : LetDecl .pure) (member : d ∈ bindings code) :
    isNatType d.type = true ∧ (classify d.value).isSome = true := by
  obtain ⟨expr, pair⟩ := supported
  have existsDec : ∃ names, decodeCode names [] code = some expr := by
    cases ids : binderIds code with
    | none => simp [decodePair, ids] at pair
    | some names =>
      cases ok : unique names with
      | false => simp [decodePair, ids, ok] at pair
      | true =>
        cases dec : decodeCode names [] code with
        | none => simp [decodePair, ids, ok, dec] at pair
        | some out =>
          simp [decodePair, ids, ok, dec] at pair
          exact ⟨names, dec.trans (congrArg some pair)⟩
  obtain ⟨names, decoded⟩ := existsDec
  exact decodeCode_binding_admitted code names [] expr decoded d member

/-- A retained zero-argument global other than Nat.zero excludes the body from
the certified fragment. ExtractClosed can produce exactly this shape. -/
theorem unsupported_of_nullary_global (code : Code .pure) (d : LetDecl .pure)
    (member : d ∈ bindings code) (name : Name) (notZero : name ≠ ``Nat.zero)
    (global : d.value = .const name [] #[]) : ¬ Supported code := by
  intro supported
  have admitted := (supported_binding_admitted code supported d member).2
  have different : (name == ``Nat.zero) = false :=
    Bool.eq_false_iff.mpr (fun h => notZero (Name.beq_iff_eq.mp h))
  simp [global, classify, different] at admitted

private theorem produceCode_structure (input : Code .pure) (names scope : List FVarId)
    (out : Code .pure) (expr : LeanInLean.DeadLet.Expr)
    (produced : produceCode names scope input = some (out, expr)) :
    (bindings out).Sublist (bindings input) ∧
      returnTarget out = returnTarget input ∧ (returnTarget input).isSome = true := by
  cases input with
  | «return» id =>
    cases hr : readVar names scope id <;> simp [produceCode, hr] at produced
    obtain ⟨rfl, _⟩ := produced
    simp [bindings, returnTarget]
  | «let» d k =>
    cases gate : (!isNatType d.type || scopeHas d.fvarId scope) with
    | true => simp [produceCode, gate] at produced
    | false =>
      cases pos : position d.fvarId names with
      | none => simp [produceCode, gate, pos] at produced
      | some index =>
        cases rhs : decodeValue names scope d.value with
        | none => simp [produceCode, gate, pos, rhs] at produced
        | some value =>
          cases tail : produceCode names (d.fvarId :: scope) k with
          | none => simp [produceCode, gate, pos, rhs, tail] at produced
          | some res =>
            obtain ⟨out', body⟩ := res
            have ih := produceCode_structure k names (d.fvarId :: scope) out' body tail
            by_cases live : LeanInLean.DeadLet.Free body index
            · simp [produceCode, gate, pos, rhs, tail, live] at produced
              obtain ⟨rfl, _⟩ := produced
              exact ⟨ih.1.cons_cons d, ih.2⟩
            · simp [produceCode, gate, pos, rhs, tail, live] at produced
              obtain ⟨rfl, _⟩ := produced
              exact ⟨ih.1.cons d, ih.2⟩
  | _ => simp [produceCode] at produced
termination_by structural input

/-- The plan only deletes whole native let declarations. It preserves their
relative order, their exact contents, and the original return operand. -/
def planFor (input output : Code .pure) : Plan :=
  let kept := (bindings output).map (·.fvarId)
  { output, erase := (bindings input).reverse.filter (fun decl => !kept.contains decl.fvarId) }

/-- The output comes from the total producer. Context edits are computed
separately, in continuation-first order, as in the original pass. -/
def build (input : Code .pure) : Option Plan :=
  (produceAccepted input).map (planFor input)

theorem build_structure (input : Code .pure) (plan : Plan)
    (planned : build input = some plan) :
    (bindings plan.output).Sublist (bindings input) ∧
      returnTarget plan.output = returnTarget input ∧ (returnTarget input).isSome = true := by
  cases hn : binderIds input with
  | none => simp [build, produceAccepted, hn] at planned
  | some names =>
    cases hu : unique names with
    | false => simp [build, produceAccepted, hn, hu] at planned
    | true =>
      cases done : produceCode names [] input with
      | none => simp [build, produceAccepted, hn, hu, done] at planned
      | some res =>
        obtain ⟨out, expr⟩ := res
        simp [build, produceAccepted, hn, hu, done] at planned
        subst plan
        exact produceCode_structure input names [] out expr done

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

/-- A body already in singleton Nat-literal normal form yields an exact
identity plan. No context entries are selected for deletion. -/
theorem build_literal_normal_form (id : FVarId) (binder : Name) (value : Nat) :
    let decl : LetDecl .pure :=
      { fvarId := id, binderName := binder, type := .const ``Nat [], value := .lit (.nat value) }
    let body := Code.let decl (.return id)
    build body = some { output := body, erase := [] } := by
  simp [build, produceAccepted, binderIds, unique, produceCode, isNatType,
    scopeHas, position, decodeValue, classify, decodeRhs, readVar, LeanInLean.DeadLet.Free,
    planFor, bindings]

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

/-- Every declaration bound by the native body has its exact entry in the
compiler context, including type and value, not just an occupied key. -/
def ContextRealizes (ctx : LCtx) (code : Code .pure) : Prop :=
  ∀ d ∈ bindings code, ctx.letDeclsPure[d.fvarId]? = some d

/-- The context transformer preserves exact declarations for the optimized
body whenever its input body was represented in the incoming context. -/
theorem build_context_realizes (input : Code .pure) (plan : Plan) (ctx : LCtx)
    (planned : build input = some plan) (realized : ContextRealizes ctx input) :
    ContextRealizes (plan.applyContext ctx) plan.output := by
  intro d hd
  have memIn := (build_structure input plan planned).1.subset hd
  have kept : ((bindings plan.output).map (·.fvarId)).contains d.fvarId = true :=
    List.contains_iff_mem.mpr (List.mem_map_of_mem hd)
  rw [build_context_lookup input plan ctx d.fvarId planned]
  simp only [kept, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
  exact realized d memIn

theorem build_sound (input : Code .pure) (plan : Plan) (env : NativeEnv)
    (planned : build input = some plan) :
    checkPassResult input plan.output = true ∧
      ∃ n, evalNative env input = some n ∧ evalNative env plan.output = some n := by
  have dom : (build input).isSome = true := by simp [planned]
  obtain ⟨p, hp, accepted⟩ := build_supported input ((build_domain input).mp dom)
  have same : p = plan := Option.some.inj (hp.symm.trans planned)
  subst p
  exact ⟨accepted, checkPassResult_native input plan.output env accepted⟩

private theorem decodeCode_return_binder (code : Code .pure) (names scope : List FVarId)
    (expr : LeanInLean.DeadLet.Expr) (id : FVarId)
    (decoded : decodeCode names scope code = some expr)
    (target : returnTarget code = some id) :
    scopeHas id scope = true ∨ ∃ d ∈ bindings code, d.fvarId = id := by
  cases code with
  | «return» var =>
    simp [returnTarget] at target
    subst var
    cases present : scopeHas id scope
    · simp [decodeCode, readVar, present] at decoded
    · exact .inl rfl
  | «let» d k =>
    cases gate : (!isNatType d.type || scopeHas d.fvarId scope) with
    | true => simp [decodeCode, gate] at decoded
    | false =>
      cases pos : position d.fvarId names with
      | none => simp [decodeCode, gate, pos] at decoded
      | some index =>
        cases rhs : decodeValue names scope d.value with
        | none => simp [decodeCode, gate, pos, rhs] at decoded
        | some value =>
          cases tail : decodeCode names (d.fvarId :: scope) k with
          | none => simp [decodeCode, gate, pos, rhs, tail] at decoded
          | some body =>
            rcases decodeCode_return_binder k names (d.fvarId :: scope) body id tail target with
              old | ⟨decl, inTail, key⟩
            · cases same : (id.name == d.fvarId.name)
              · exact .inl (by simpa [scopeHas, same] using old)
              · exact .inr ⟨d, by simp [bindings],
                  (congrArg FVarId.mk (Name.beq_iff_eq.mp same)).symm⟩
            · exact .inr ⟨decl, by simp [bindings, inTail], key⟩
  | _ => simp [returnTarget] at target
termination_by structural code

/-- A successful plan retains the original return operand and the native
declaration that binds it. In particular a certified closed body never
returns a free variable from the surrounding context. -/
theorem build_return_binding (input : Code .pure) (plan : Plan)
    (planned : build input = some plan) :
    ∃ d ∈ bindings plan.output,
      returnTarget input = some d.fvarId ∧ returnTarget plan.output = some d.fvarId := by
  obtain ⟨checked, _⟩ := build_sound input plan (fun _ => 0) planned
  obtain ⟨_, b, pair, _⟩ := checkPassResult_sound input plan.output checked
  have shape := build_structure input plan planned
  cases ht : returnTarget plan.output with
  | none => simp [← shape.2.1, ht] at shape
  | some id =>
    have outputDecodes : ∃ names, decodeCode names [] plan.output = some b := by
      unfold decodePair at pair
      cases hn : binderIds input with
      | none => simp [hn] at pair
      | some names =>
        cases hu : unique names with
        | false => simp [hn, hu] at pair
        | true =>
          cases hi : decodeCode names [] input with
          | none => simp [hn, hu, hi] at pair
          | some expr =>
            cases ho : decodeCode names [] plan.output with
            | none => simp [hn, hu, hi, ho] at pair
            | some out =>
              simp [hn, hu, hi, ho] at pair
              exact ⟨names, ho.trans (congrArg some pair.2)⟩
    obtain ⟨names, decoded⟩ := outputDecodes
    obtain ⟨d, hd, key⟩ := (decodeCode_return_binder plan.output names [] b id decoded ht).resolve_left
      (by simp [scopeHas])
    subst id
    exact ⟨d, hd, shape.2.1.symm.trans ht, rfl⟩

theorem openSupported_binding_admitted (params : Array (Param .pure))
    (code : Code .pure) (supported : OpenSupported params code)
    (d : LetDecl .pure) (member : d ∈ bindings code) :
    isNatType d.type = true ∧ (classify d.value).isSome = true := by
  obtain ⟨_, names, expr, hd⟩ := openSupported_decodes params code supported
  exact decodeCode_binding_admitted code names (parameterIds params) expr hd d member

/-- A parameterized plan edits only the let table; the parameter array is
not an input to the erasure calculation and is never rewritten. -/
def buildOpen (params : Array (Param .pure)) (input : Code .pure) : Option Plan :=
  (produceOpen params input).map (planFor input)

theorem buildOpen_domain (params : Array (Param .pure)) (input : Code .pure) :
    (buildOpen params input).isSome = true ↔ OpenSupported params input := by
  rw [← produceOpen_domain]
  cases h : produceOpen params input <;> simp [buildOpen, h]

theorem buildOpen_structure (params : Array (Param .pure)) (input : Code .pure)
    (plan : Plan) (planned : buildOpen params input = some plan) :
    (bindings plan.output).Sublist (bindings input) ∧
      returnTarget plan.output = returnTarget input ∧ (returnTarget input).isSome = true := by
  cases hn : openNames params input with
  | none => simp [buildOpen, produceOpen, hn] at planned
  | some names =>
    cases done : produceCode names (parameterIds params) input with
    | none => simp [buildOpen, produceOpen, hn, done] at planned
    | some res =>
      obtain ⟨out, expr⟩ := res
      simp [buildOpen, produceOpen, hn, done] at planned
      subst plan
      exact produceCode_structure input names (parameterIds params) out expr done

theorem buildOpen_sound (params : Array (Param .pure)) (input : Code .pure)
    (plan : Plan) (planned : buildOpen params input = some plan) :
    checkOpenResult params input plan.output = true ∧
      ∀ env, ∃ n, evalNative env input = some n ∧ evalNative env plan.output = some n := by
  have dom : (buildOpen params input).isSome = true := by simp [planned]
  obtain ⟨out, produced, checked, preserves⟩ :=
    produceOpen_preserves params input ((buildOpen_domain params input).mp dom)
  have same : planFor input out = plan := by simpa [buildOpen, produced] using planned
  subst plan
  exact ⟨checked, preserves⟩

theorem buildOpen_erase_spec (params : Array (Param .pure)) (input : Code .pure)
    (plan : Plan) (d : LetDecl .pure) (planned : buildOpen params input = some plan) :
    d ∈ plan.erase ↔ d ∈ bindings input ∧
      ((bindings plan.output).map (·.fvarId)).contains d.fvarId = false := by
  cases produced : produceOpen params input with
  | none => simp [buildOpen, produced] at planned
  | some out =>
    simp [buildOpen, produced] at planned
    subst plan
    simp [planFor, List.mem_filter]

theorem buildOpen_context_realizes (params : Array (Param .pure)) (input : Code .pure)
    (plan : Plan) (ctx : LCtx) (planned : buildOpen params input = some plan)
    (realized : ContextRealizes ctx input) :
    ContextRealizes (plan.applyContext ctx) plan.output := by
  intro d hd
  have memIn := (buildOpen_structure params input plan planned).1.subset hd
  have kept : ((bindings plan.output).map (·.fvarId)).contains d.fvarId = true :=
    List.contains_iff_mem.mpr (List.mem_map_of_mem hd)
  have notErased : (plan.erase.map (·.fvarId)).contains d.fvarId = false := by
    cases h : (plan.erase.map (·.fvarId)).contains d.fvarId with
    | false => rfl
    | true =>
      obtain ⟨erased, he, same⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
      have absent := ((buildOpen_erase_spec params input plan erased planned).mp he).2
      rw [same, kept] at absent
      contradiction
  rw [Plan.applyContext, eraseContext_lookup]
  rw [notErased]; exact realized d memIn

end LeanInLean.CompilerPlan
