import Lean.Compiler.LCNF.ElimDead
import LeanInLean.DeadLet

/-! A fail-closed checker for a straight-line, pure Nat subset of Lean's LCNF. -/

namespace LeanInLean.LCNFBridge

open Lean Lean.Compiler.LCNF
open LeanInLean.DeadLet

private def binderIds : Code .pure → Option (List FVarId)
  | .let decl k => (decl.fvarId :: ·) <$> binderIds k
  | .return _ => some []
  | _ => none

private def unique : List FVarId → Bool
  | [] => true
  | key :: keys => !keys.contains key && unique keys

private def position (id : FVarId) : List FVarId → Option Nat
  | [] => none
  | key :: keys => if id.name = key.name then some 0 else Nat.succ <$> position id keys

private def readVar (names scope : List FVarId) (id : FVarId) :
    Option DeadLet.Expr := do
  if !scope.contains id then none
  else return .var (← position id names)

private inductive NatRhs where
  | literal (n : Nat)
  | alias (x : FVarId)
  | succ (x : FVarId)
  | add (a b : FVarId)

/-- Syntactic whitelist shared by the decoder and the native semantics. -/
private def classify : LetValue .pure → Option NatRhs
  | .lit (.nat n) => some (.literal n)
  | .fvar id args => if args.isEmpty then some (.alias id) else none
  | .const fn levels args _ =>
    if !levels.isEmpty then none
    else
      match args.toList with
      | [] => if fn == ``Nat.zero then some (.literal 0) else none
      | [.fvar x] => if fn == ``Nat.succ then some (.succ x) else none
      | [.fvar a, .fvar b] => if fn == ``Nat.add then some (.add a b) else none
      | _ => none
  | _ => none

private def decodeRhs (names scope : List FVarId) : NatRhs → Option DeadLet.Expr
  | .literal n => some (.lit n)
  | .alias x => readVar names scope x
  | .succ x => do return .add (← readVar names scope x) (.lit 1)
  | .add a b => do return .add (← readVar names scope a) (← readVar names scope b)

private def decodeValue (names scope : List FVarId) (value : LetValue .pure) :
    Option DeadLet.Expr :=
  (classify value).bind (decodeRhs names scope)

private def isNatType : Lean.Expr → Bool
  | .const name [] => name == ``Nat
  | _ => false

private def decodeCode (names scope : List FVarId) :
    Code .pure → Option DeadLet.Expr
  | .return id => readVar names scope id
  | .let decl k => do
    if !isNatType decl.type || scope.contains decl.fvarId then none
    else
      let x ← position decl.fvarId names
      let rhs ← decodeValue names scope decl.value
      let body ← decodeCode names (decl.fvarId :: scope) k
      return .letE x rhs body
  | _ => none

/-- Decode both sides with a common numbering taken from the input.
Reject unsupported constructs, duplicate binders, and out-of-scope references. -/
def decodePair (input output : Code .pure) :
    Option (DeadLet.Expr × DeadLet.Expr) := do
  let names ← binderIds input
  if unique names then
    let a ← decodeCode names [] input
    let b ← decodeCode names [] output
    return (a, b)
  else none

/-- Accept only if the real output decodes to the verified optimizer's output. -/
def checkPassResult (input output : Code .pure) : Bool :=
  match decodePair input output with
  | some (a, b) => decide (b = elimDead a)
  | none => false

/-- Successful validation implies preservation in the modeled Nat semantics.
This theorem does not assume that the upstream pass always validates. -/
theorem checkPassResult_sound (input output : Code .pure)
    (accepted : checkPassResult input output = true) :
    ∃ a b, decodePair input output = some (a, b) ∧ ∀ env, eval b env = eval a env := by
  cases h : decodePair input output with
  | none => simp [checkPassResult, h] at accepted
  | some pair =>
    rcases pair with ⟨a, b⟩
    have eq : b = elimDead a := by simpa [checkPassResult, h] using accepted
    exact ⟨a, b, rfl, fun env => eq.symm ▸ elimDead_correct a env⟩

/-- Native environments are keyed by Lean's own free-variable identifiers. -/
abbrev NativeEnv := FVarId → Nat

private def bindNative (env : NativeEnv) (x : FVarId) (value : Nat) : NativeEnv :=
  fun y => if y.name = x.name then value else env y

private def evalRhs (env : NativeEnv) : NatRhs → Nat
  | .literal n => n
  | .alias x => env x
  | .succ x => Nat.succ (env x)
  | .add a b => env a + env b

/-- A direct evaluator for the selected native instructions. It does not
renumber variables, call the decoder, or invoke the model's evaluator.
The decoder, not this function, checks local types and closedness. -/
def evalNative (env : NativeEnv) : Code .pure → Option Nat
  | .return id => some (env id)
  | .let decl k => do
    let rhs ← classify decl.value
    evalNative (bindNative env decl.fvarId (evalRhs env rhs)) k
  | _ => none

private theorem position_lookup (id : FVarId) (names : List FVarId) {n : Nat}
    (h : position id names = some n) : names[n]? = some id := by
  induction names generalizing n with
  | nil => simp [position] at h
  | cons key keys ih =>
    by_cases e : id.name = key.name
    · have e' : id = key := by cases id; cases key; simp_all
      subst key
      have hn : 0 = n := by simpa [position] using h
      subst n
      rfl
    · cases tail : position id keys with
      | none => simp [position, e, tail] at h
      | some j =>
        have hn : j + 1 = n := by simpa [position, e, tail] using h
        subst n
        simpa using ih tail

private def Agree (names : List FVarId) (native : NativeEnv) (model : DeadLet.Env) : Prop :=
  ∀ id n, position id names = some n → model n = native id

private theorem agree_init (names : List FVarId) (native : NativeEnv) :
    Agree names native (fun n => (names[n]?.map native).getD 0) := by
  intro id n h
  simp [position_lookup id names h]

private theorem agree_bind {names : List FVarId} {native : NativeEnv}
    {model : DeadLet.Env} {id : FVarId} {n : Nat}
    (h : Agree names native model) (pos : position id names = some n) (value : Nat) :
    Agree names (bindNative native id value) (DeadLet.bind model n value) := by
  intro other j pos'
  by_cases e : other.name = id.name
  · have e' : other = id := by cases other; cases id; simp_all
    subst other
    have eq : n = j := Option.some.inj (pos.symm.trans pos')
    subst j
    simp [bindNative, DeadLet.bind]
  · have eq : j ≠ n := by
      intro same
      subst j
      have h1 := position_lookup other names pos'
      have h2 := position_lookup id names pos
      exact e (congrArg FVarId.name (Option.some.inj (h1.symm.trans h2)))
    simpa [bindNative, DeadLet.bind, eq, e] using h other j pos'

private theorem readVar_correct {names scope : List FVarId}
    {native : NativeEnv} {model : DeadLet.Env} {id : FVarId} {expr : DeadLet.Expr}
    (agree : Agree names native model) (h : readVar names scope id = some expr) :
    eval expr model = native id := by
  unfold readVar at h
  split at h
  · simp at h
  · cases pos : position id names with
    | none => simp [pos] at h
    | some n =>
      simp [pos] at h
      subst expr
      exact agree id n pos

private theorem decodeRhs_correct {names scope : List FVarId}
    {native : NativeEnv} {model : DeadLet.Env} {rhs : NatRhs} {expr : DeadLet.Expr}
    (agree : Agree names native model) (h : decodeRhs names scope rhs = some expr) :
    eval expr model = evalRhs native rhs := by
  cases rhs with
  | literal n =>
    simp [decodeRhs] at h
    subst expr
    rfl
  | alias x =>
    exact readVar_correct agree h
  | succ x =>
    cases hx : readVar names scope x with
    | none => simp [decodeRhs, hx] at h
    | some a =>
      simp [decodeRhs, hx] at h
      subst expr
      simp [eval, evalRhs, readVar_correct agree hx, Nat.succ_eq_add_one]
  | add x y =>
    cases hx : readVar names scope x <;> cases hy : readVar names scope y <;>
      simp [decodeRhs, hx, hy] at h
    subst expr
    simp [eval, evalRhs, readVar_correct agree hx, readVar_correct agree hy]

private theorem decodeCode_correct (code : Code .pure) {names scope : List FVarId}
    {native : NativeEnv} {model : DeadLet.Env} {expr : DeadLet.Expr}
    (agree : Agree names native model) (translated : decodeCode names scope code = some expr) :
    evalNative native code = some (eval expr model) := by
  cases code with
  | «return» id =>
    simp only [evalNative]
    rw [readVar_correct agree translated]
  | «let» decl k =>
    unfold decodeCode at translated
    split at translated
    · simp at translated
    · cases pos : position decl.fvarId names with
      | none => simp [pos] at translated
      | some index =>
        cases he : decodeValue names scope decl.value with
        | none => simp [pos, he] at translated
        | some rhsExpr =>
          cases hk : decodeCode names (decl.fvarId :: scope) k with
          | none => simp [pos, he, hk] at translated
          | some bodyExpr =>
            simp [pos, he, hk] at translated
            subst expr
            cases hRhs : classify decl.value with
            | none => simp [decodeValue, hRhs] at he
            | some rhs =>
              have rhsDecoded : decodeRhs names scope rhs = some rhsExpr := by
                simpa [decodeValue, hRhs] using he
              have rhsValue := decodeRhs_correct agree rhsDecoded
              simp [evalNative, hRhs, eval]
              rw [rhsValue]
              exact decodeCode_correct k (agree_bind agree pos _) hk
  | _ => simp [decodeCode] at translated
termination_by structural code

/-- An accepted pair produces the same Nat by direct evaluation of both
native programs. The result is defined on both sides, not merely equal as
an optional value. -/
theorem checkPassResult_native (input output : Code .pure) (env : NativeEnv)
    (accepted : checkPassResult input output = true) :
    ∃ n, evalNative env input = some n ∧ evalNative env output = some n := by
  obtain ⟨a, b, hPair, agrees⟩ := checkPassResult_sound input output accepted
  unfold decodePair at hPair
  cases hNames : binderIds input <;> simp [hNames] at hPair
  rename_i names
  have decoded := hPair.2
  cases ha : decodeCode names [] input <;> cases hb : decodeCode names [] output <;>
    simp [ha, hb] at decoded
  obtain ⟨rfl, rfl⟩ := decoded
  let model : DeadLet.Env := fun i => (names[i]?.map env).getD 0
  refine ⟨eval _ model, decodeCode_correct input (agree_init names env) ha, ?_⟩
  rw [decodeCode_correct output (agree_init names env) hb, agrees model]

end LeanInLean.LCNFBridge
