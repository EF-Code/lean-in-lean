module

public import LeanInLean.CompilerPlan

public section

namespace LeanInLean.ContextGuard

open Lean Lean.Compiler.LCNF LeanInLean.CompilerPlan LeanInLean.LCNFBridge

private inductive ValueKey where
  | literal (n : Nat)
  | alias (id : Name)
  | global (name : Name) (args : List Name)
  deriving DecidableEq

private def namesFromArgs : List (Arg .pure) → Option (List Name)
  | [] => some []
  | .fvar id :: rest => (id.name :: ·) <$> namesFromArgs rest
  | _ => none

private def argsFromNames (args : List Name) : List (Arg .pure) :=
  args.map fun n => .fvar ⟨n⟩

private theorem args_roundtrip (args : List (Arg .pure)) (names : List Name)
    (h : namesFromArgs args = some names) : argsFromNames names = args := by
  induction args generalizing names with
  | nil => simp [namesFromArgs] at h; subst names; rfl
  | cons a as ih =>
    cases a with
    | fvar id =>
      cases done : namesFromArgs as with
      | none => simp [namesFromArgs, done] at h
      | some ns =>
        simp [namesFromArgs, done] at h
        subst names
        simpa [argsFromNames] using ih ns done
    | _ => simp [namesFromArgs] at h

private def valueKey : LetValue .pure → Option ValueKey
  | .lit (.nat n) => some (.literal n)
  | .fvar id args => if args.isEmpty then some (.alias id.name) else none
  | .const name [] args => .global name <$> namesFromArgs args.toList
  | _ => none

private def valueFromKey : ValueKey → LetValue .pure
  | .literal n => .lit (.nat n)
  | .alias id => .fvar ⟨id⟩ #[]
  | .global name args => .const name [] (argsFromNames args).toArray

private theorem value_roundtrip (v : LetValue .pure) (key : ValueKey)
    (h : valueKey v = some key) : valueFromKey key = v := by
  cases v with
  | lit literal =>
    cases literal <;> simp [valueKey] at h
    subst key
    rfl
  | fvar id args =>
    cases emp : args.isEmpty with
    | false => simp [valueKey, emp] at h
    | true =>
      simp [valueKey, emp] at h
      subst key
      have empty : args = #[] := Array.isEmpty_iff.mp emp
      subst args
      rfl
  | const name levels args =>
    cases levels with
    | cons => simp [valueKey] at h
    | nil =>
      cases parsed : namesFromArgs args.toList with
      | none => simp [valueKey, parsed] at h
      | some names =>
        simp [valueKey, parsed] at h
        subst key
        simp [valueFromKey, args_roundtrip args.toList names parsed]
  | _ => simp [valueKey] at h

private theorem valueKey_complete (val : LetValue .pure)
    (admitted : (classify val).isSome = true) : (valueKey val).isSome = true := by
  cases val with
  | lit literal => cases literal <;> simp [classify, valueKey] at *
  | fvar id args => cases h : args.isEmpty <;> simp [classify, valueKey, h] at *
  | const name levels args =>
    cases levels with
    | cons => simp [classify] at admitted
    | nil =>
      cases h : args.toList with
      | nil => simp [valueKey, namesFromArgs, h]
      | cons a rest =>
        cases rest with
        | nil => cases a <;> simp [classify, valueKey, namesFromArgs, h] at *
        | cons b rest =>
          cases rest with
          | nil => cases a <;> cases b <;> simp [classify, valueKey, namesFromArgs, h] at *
          | cons => simp [classify, h] at admitted
  | _ => simp [classify] at admitted

private structure LetKey where
  id : Name
  binder : Name
  value : ValueKey
  deriving DecidableEq

private def declKey (d : LetDecl .pure) : Option LetKey :=
  match d.type with
  | .const name [] =>
    if name = ``Nat then (fun k => ⟨d.fvarId.name, d.binderName, k⟩) <$> valueKey d.value
    else none
  | _ => none

private def declFromKey (k : LetKey) : LetDecl .pure :=
  { fvarId := ⟨k.id⟩, binderName := k.binder, type := .const ``Nat [], value := valueFromKey k.value }

private theorem decl_roundtrip (d : LetDecl .pure) (k : LetKey)
    (h : declKey d = some k) : declFromKey k = d := by
  rcases d with ⟨id, binder, ty, val⟩
  cases ty with
  | const name levels =>
    cases levels with
    | cons => simp [declKey] at h
    | nil =>
      by_cases hn : name = ``Nat
      · subst name
        cases hv : valueKey val with
        | none => simp [declKey, hv] at h
        | some key =>
          simp [declKey, hv] at h
          subst k
          simp [declFromKey, value_roundtrip val key hv]
      · simp [declKey, hn] at h
  | _ => simp [declKey] at h

/-- Compare an exact representation of the whole declaration, not the
compiler's general-purpose expression equality. Unrepresented shapes fail
closed; literals, aliases and zero-level applications to variables roundtrip. -/
def exactDecl (expected observed : LetDecl .pure) : Bool :=
  match declKey expected, declKey observed with
  | some a, some b => decide (a = b)
  | _, _ => false

theorem exactDecl_sound (expected observed : LetDecl .pure)
    (checked : exactDecl expected observed = true) : expected = observed := by
  cases he : declKey expected <;> cases ho : declKey observed <;>
    simp [exactDecl, he, ho] at checked
  rename_i a b
  exact (decl_roundtrip expected a he).symm.trans
    ((congrArg declFromKey checked).trans (decl_roundtrip observed b ho))

def checkContext (ctx : LCtx) (body : Code .pure) : Bool :=
  (bindings body).all fun d =>
    match ctx.letDeclsPure[d.fvarId]? with
    | some observed => exactDecl d observed
    | none => false

/-- Every accepted context meets the kernel-level exact lookup premise. -/
theorem checkContext_sound (ctx : LCtx) (body : Code .pure)
    (checked : checkContext ctx body = true) : ContextRealizes ctx body := by
  intro d hd
  have ok := List.all_eq_true.mp checked d hd
  cases lookup : ctx.letDeclsPure[d.fvarId]? with
  | none => simp [lookup] at ok
  | some observed =>
    have same := exactDecl_sound d observed (by simpa [lookup] using ok)
    exact congrArg some same.symm

private theorem declKey_complete (d : LetDecl .pure) (typed : isNatType d.type = true)
    (admitted : (classify d.value).isSome = true) : (declKey d).isSome = true := by
  rcases d with ⟨id, binder, ty, val⟩
  have hv := valueKey_complete val admitted
  cases ty with
  | const name levels =>
    cases levels with
    | cons => simp [isNatType] at typed
    | nil =>
      simp [isNatType] at typed
      subst name
      cases h : valueKey val <;> simp [declKey, h] at *
  | _ => simp [isNatType] at typed

theorem checkContext_complete (ctx : LCtx) (body : Code .pure)
    (supported : Supported body) (realized : ContextRealizes ctx body) :
    checkContext ctx body = true := by
  apply List.all_eq_true.mpr
  intro d hd
  have ⟨typed, admitted⟩ := supported_binding_admitted body supported d hd
  have recognized := declKey_complete d typed admitted
  rw [realized d hd]
  cases h : declKey d <;> simp [exactDecl, h] at *

def guardedPlan (ctx : LCtx) (body : Code .pure) : Option Plan :=
  if checkContext ctx body then build body else none

theorem guardedPlan_sound (ctx : LCtx) (body : Code .pure) (plan : Plan)
    (admitted : guardedPlan ctx body = some plan) :
    build body = some plan ∧ ContextRealizes ctx body ∧
      ContextRealizes (plan.applyContext ctx) plan.output := by
  cases checked : checkContext ctx body with
  | false => simp [guardedPlan, checked] at admitted
  | true =>
    have built : build body = some plan := by simpa [guardedPlan, checked] using admitted
    have exactInput := checkContext_sound ctx body checked
    exact ⟨built, exactInput, build_context_realizes body plan ctx built exactInput⟩

/-- On the entire certified syntax, the exact context test is both sound
and complete. Unsupported bodies and mismatched contexts cannot enter. -/
theorem guardedPlan_domain (ctx : LCtx) (body : Code .pure) :
    (guardedPlan ctx body).isSome = true ↔ Supported body ∧ ContextRealizes ctx body := by
  constructor
  · intro admitted
    cases h : guardedPlan ctx body with
    | none => simp [h] at admitted
    | some plan =>
      obtain ⟨built, exactInput, _⟩ := guardedPlan_sound ctx body plan h
      exact ⟨(build_domain body).mp (by simp [built]), exactInput⟩
  · rintro ⟨supported, exactInput⟩
    simp [guardedPlan, checkContext_complete ctx body supported exactInput,
      (build_domain body).mpr supported]

/-- Matching native context is exactly the remaining condition for the
guarded identity plan once the body is a singleton Nat literal. -/
theorem guarded_literal_normal_form (ctx : LCtx) (id : FVarId) (binder : Name) (value : Nat) :
    let decl : LetDecl .pure :=
      { fvarId := id, binderName := binder, type := .const ``Nat [], value := .lit (.nat value) }
    let body := Code.let decl (.return id)
    guardedPlan ctx body = some { output := body, erase := [] } ↔
      ctx.letDeclsPure[id]? = some decl := by
  let d : LetDecl .pure :=
    { fvarId := id, binderName := binder, type := .const ``Nat [], value := .lit (.nat value) }
  let body := Code.let d (.return id)
  change guardedPlan ctx body = some { output := body, erase := [] } ↔
    ctx.letDeclsPure[id]? = some d
  have built : build body = some { output := body, erase := [] } :=
    build_literal_normal_form id binder value
  have supported : Supported body := (build_domain body).mp (by rw [built]; rfl)
  constructor
  · intro admitted
    have ctxOk := (guardedPlan_sound _ _ _ admitted).2.1
    exact ctxOk d (by simp [body, bindings])
  · intro lookup
    have ctxOk : ContextRealizes ctx body := by
      intro decl member
      have eq : decl = d := by simpa [body, bindings] using member
      subst decl
      exact lookup
    simp [guardedPlan, checkContext_complete _ _ supported ctxOk, built]

/-- Verify exact parameter records rather than relying on the generic
expression BEq instance; the accepted type is the literal Nat constant. -/
def exactParam (expected observed : Param .pure) : Bool :=
  isNatType expected.type && isNatType observed.type &&
    decide (expected.fvarId.name = observed.fvarId.name) &&
    decide (expected.binderName = observed.binderName) &&
    decide (expected.borrow = observed.borrow)

theorem exactParam_sound (expected observed : Param .pure)
    (checked : exactParam expected observed = true) : expected = observed := by
  rcases expected with ⟨ei, eb, et, er⟩
  rcases observed with ⟨oi, ob, ot, orr⟩
  cases ei; cases oi
  cases et <;> cases ot <;> simp [exactParam, isNatType] at checked
  rename_i en el on ol
  cases el <;> cases ol <;> simp at checked
  simp_all

def ParamsRealize (ctx : LCtx) (params : Array (Param .pure)) : Prop :=
  ∀ p ∈ params.toList, ctx.paramsPure[p.fvarId]? = some p

def checkParams (ctx : LCtx) (params : Array (Param .pure)) : Bool :=
  params.toList.all fun p =>
    match ctx.paramsPure[p.fvarId]? with
    | some observed => exactParam p observed
    | none => false

theorem checkParams_sound (ctx : LCtx) (params : Array (Param .pure))
    (checked : checkParams ctx params = true) : ParamsRealize ctx params := by
  intro p hp
  have ok := List.all_eq_true.mp checked p hp
  cases lookup : ctx.paramsPure[p.fvarId]? with
  | none => simp [lookup] at ok
  | some observed =>
    have same := exactParam_sound p observed (by simpa [lookup] using ok)
    exact congrArg some same.symm

theorem checkParams_complete (ctx : LCtx) (params : Array (Param .pure))
    (typed : params.all (fun p => isNatType p.type) = true)
    (realized : ParamsRealize ctx params) : checkParams ctx params = true := by
  apply List.all_eq_true.mpr
  intro p hp
  have tl : params.toList.all (fun p => isNatType p.type) = true := by simpa using typed
  have ty : isNatType p.type = true := List.all_eq_true.mp tl p hp
  rw [realized p hp]
  simp [exactParam, ty]

theorem checkOpenContext_complete (ctx : LCtx) (params : Array (Param .pure))
    (body : Code .pure) (supported : OpenSupported params body)
    (realized : ContextRealizes ctx body) : checkContext ctx body = true := by
  apply List.all_eq_true.mpr
  intro d hd
  have ⟨typed, admitted⟩ := openSupported_binding_admitted params body supported d hd
  have recognized := declKey_complete d typed admitted
  rw [realized d hd]
  cases h : declKey d <;> simp [exactDecl, h] at *

def guardedOpenPlan (ctx : LCtx) (params : Array (Param .pure)) (body : Code .pure) :
    Option Plan :=
  if checkParams ctx params && checkContext ctx body then buildOpen params body else none

theorem guardedOpenPlan_sound (ctx : LCtx) (params : Array (Param .pure))
    (body : Code .pure) (plan : Plan) (admitted : guardedOpenPlan ctx params body = some plan) :
    buildOpen params body = some plan ∧
      ParamsRealize ctx params ∧ ContextRealizes ctx body ∧
      ParamsRealize (plan.applyContext ctx) params ∧
      ContextRealizes (plan.applyContext ctx) plan.output ∧
      (∀ env, ∃ n, evalNative env body = some n ∧ evalNative env plan.output = some n) := by
  cases hp : checkParams ctx params <;> cases hc : checkContext ctx body <;>
    simp [guardedOpenPlan, hp, hc] at admitted
  have built : buildOpen params body = some plan := admitted
  have exactParams := checkParams_sound ctx params hp
  have exactInput := checkContext_sound ctx body hc
  refine ⟨built, exactParams, exactInput, ?_, buildOpen_context_realizes params body plan ctx built exactInput,
    (buildOpen_sound params body plan built).2⟩
  intro p hm
  change (eraseContext ctx plan.erase).paramsPure[p.fvarId]? = some p
  rw [(eraseContext_other_tables ctx plan.erase).1]
  exact exactParams p hm

theorem guardedOpenPlan_domain (ctx : LCtx) (params : Array (Param .pure))
    (body : Code .pure) :
    (guardedOpenPlan ctx params body).isSome = true ↔
      OpenSupported params body ∧ ParamsRealize ctx params ∧ ContextRealizes ctx body := by
  constructor
  · intro accepted
    cases h : guardedOpenPlan ctx params body with
    | none => simp [h] at accepted
    | some plan =>
      obtain ⟨built, p, c, _, _, _⟩ := guardedOpenPlan_sound ctx params body plan h
      exact ⟨(buildOpen_domain params body).mp (by simp [built]), p, c⟩
  · rintro ⟨supported, p, c⟩
    have typed := (openSupported_decodes params body supported).1
    simp [guardedOpenPlan, checkParams_complete ctx params typed p,
      checkOpenContext_complete ctx params body supported c,
      (buildOpen_domain params body).mpr supported]

end LeanInLean.ContextGuard
