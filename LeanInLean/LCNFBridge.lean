module

public import Lean.Compiler.LCNF.Basic
public import LeanInLean.DeadLet
import all Lean.Expr

@[expose] public section

/-! A fail-closed checker for a straight-line, pure Nat subset of Lean's LCNF. -/

namespace LeanInLean.LCNFBridge

open Lean Lean.Compiler.LCNF
open LeanInLean.DeadLet

def binderIds : Code .pure → Option (List FVarId)
  | .let decl k => (decl.fvarId :: ·) <$> binderIds k
  | .return _ => some []
  | _ => none

def scopeHas (id : FVarId) : List FVarId → Bool
  | [] => false
  | key :: keys => (id.name == key.name) || scopeHas id keys

private theorem scopeHas_eq_contains (id : FVarId) (scope : List FVarId) :
    scopeHas id scope = scope.contains id := by
  induction scope with
  | nil => rfl
  | cons key tail ih =>
    rw [scopeHas, List.contains_cons, ih]
    cases id; cases key; rfl

def unique : List FVarId → Bool
  | [] => true
  | key :: keys => !scopeHas key keys && unique keys

def position (id : FVarId) : List FVarId → Option Nat
  | [] => none
  | key :: keys => if id.name = key.name then some 0 else Nat.succ <$> position id keys

def readVar (names scope : List FVarId) (id : FVarId) :
    Option DeadLet.Expr := do
  if !scopeHas id scope then none
  else return .var (← position id names)

inductive NatRhs where
  | literal (n : Nat)
  | alias (x : FVarId)
  | succ (x : FVarId)
  | add (a b : FVarId)
  | mul (a b : FVarId)
  | sub (a b : FVarId)
  | div (a b : FVarId)
  | mod (a b : FVarId)

/-- Syntactic whitelist shared by the decoder and the native semantics. -/
def classify : LetValue .pure → Option NatRhs
  | .lit (.nat n) => some (.literal n)
  | .fvar id args => if args.isEmpty then some (.alias id) else none
  | .const fn levels args _ =>
    if !levels.isEmpty then none
    else
      match args.toList with
      | [] => if fn == ``Nat.zero then some (.literal 0) else none
      | [.fvar x] => if fn == ``Nat.succ then some (.succ x) else none
      | [.fvar a, .fvar b] =>
        if fn == ``Nat.add then some (.add a b)
        else if fn == ``Nat.mul then some (.mul a b)
        else if fn == ``Nat.sub then some (.sub a b)
        else if fn == ``Nat.div then some (.div a b)
        else if fn == ``Nat.mod then some (.mod a b)
        else none
      | _ => none
  | _ => none

def decodeRhs (names scope : List FVarId) : NatRhs → Option DeadLet.Expr
  | .literal n => some (.lit n)
  | .alias x => readVar names scope x
  | .succ x => do return .add (← readVar names scope x) (.lit 1)
  | .add a b => do return .add (← readVar names scope a) (← readVar names scope b)
  | .mul a b => do return .mul (← readVar names scope a) (← readVar names scope b)
  | .sub a b => do return .sub (← readVar names scope a) (← readVar names scope b)
  | .div a b => do return .div (← readVar names scope a) (← readVar names scope b)
  | .mod a b => do return .mod (← readVar names scope a) (← readVar names scope b)

def decodeValue (names scope : List FVarId) (value : LetValue .pure) :
    Option DeadLet.Expr :=
  (classify value).bind (decodeRhs names scope)

def isNatType : Lean.Expr → Bool
  | .const name [] => name == ``Nat
  | _ => false

def decodeCode (names scope : List FVarId) :
    Code .pure → Option DeadLet.Expr
  | .return id => readVar names scope id
  | .let decl k => do
    if !isNatType decl.type || scopeHas decl.fvarId scope then none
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

/-- Validation also certifies that the decoded output contains no dead
let at any nesting depth, and optimizing that model again is an identity. -/
theorem checkPassResult_normal_form (input output : Code .pure)
    (accepted : checkPassResult input output = true) :
    ∃ a b, decodePair input output = some (a, b) ∧
      LiveNormal b ∧ elimDead b = b := by
  cases h : decodePair input output with
  | none => simp [checkPassResult, h] at accepted
  | some pair =>
    rcases pair with ⟨a, b⟩
    have eq : b = elimDead a := by simpa [checkPassResult, h] using accepted
    subst b
    exact ⟨a, elimDead a, rfl, elimDead_normal a, elimDead_idempotent a⟩


/-- Native environments are keyed by Lean's own free-variable identifiers. -/
abbrev NativeEnv := FVarId → Nat

def bindNative (env : NativeEnv) (x : FVarId) (value : Nat) : NativeEnv :=
  fun y => if y.name = x.name then value else env y

def evalRhs (env : NativeEnv) : NatRhs → Nat
  | .literal n => n
  | .alias x => env x
  | .succ x => Nat.succ (env x)
  | .add a b => env a + env b
  | .mul a b => env a * env b
  | .sub a b => env a - env b
  | .div a b => env a / env b
  | .mod a b => env a % env b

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
  | mul x y =>
    cases hx : readVar names scope x <;> cases hy : readVar names scope y <;>
      simp [decodeRhs, hx, hy] at h
    subst expr
    simp [eval, evalRhs, readVar_correct agree hx, readVar_correct agree hy]
  | sub x y =>
    cases hx : readVar names scope x <;> cases hy : readVar names scope y <;>
      simp [decodeRhs, hx, hy] at h
    subst expr
    simp [eval, evalRhs, readVar_correct agree hx, readVar_correct agree hy]
  | div x y =>
    cases hx : readVar names scope x <;> cases hy : readVar names scope y <;>
      simp [decodeRhs, hx, hy] at h
    subst expr
    simp [eval, evalRhs, readVar_correct agree hx, readVar_correct agree hy]
  | mod x y =>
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

private def ScopeDrop (gone : FVarId) (old new : List FVarId) : Prop :=
  scopeHas gone old = true ∧
  (∀ id, scopeHas id new = true → scopeHas id old = true) ∧
  (∀ id, scopeHas id old = true → scopeHas id new = false → id = gone)

private theorem ScopeDrop.head (gone : FVarId) (scope : List FVarId) :
    ScopeDrop gone (gone :: scope) scope := by
  refine ⟨by simp [scopeHas], ?_, ?_⟩
  · intro id h
    simp [scopeHas, h]
  · intro id hOld hNew
    have e : id.name = gone.name := by
      simpa [scopeHas, hNew, Name.beq_iff_eq] using hOld
    cases id; cases gone; simp_all

private theorem ScopeDrop.keep {gone : FVarId} {old new : List FVarId}
    (drop : ScopeDrop gone old new) (keep : FVarId) :
    ScopeDrop gone (keep :: old) (keep :: new) := by
  refine ⟨by simp [scopeHas, drop.1], ?_, ?_⟩
  · intro id
    cases h : (id.name == keep.name) with
    | false => simpa [scopeHas, h] using drop.2.1 id
    | true => simp [scopeHas, h]
  · intro id hOld hNew
    cases h : (id.name == keep.name) with
    | false =>
      exact drop.2.2 id (by simpa [scopeHas, h] using hOld)
        (by simpa [scopeHas, h] using hNew)
    | true => simp [scopeHas, h] at hNew

private theorem readVar_drop {names old new : List FVarId} {gone id : FVarId}
    {n : Nat} {expr : DeadLet.Expr}
    (drop : ScopeDrop gone old new) (posGone : position gone names = some n)
    (h : readVar names old id = some expr) (unused : ¬ Free expr n) :
    readVar names new id = some expr := by
  cases hOld : scopeHas id old with
  | false => simp [readVar, hOld] at h
  | true =>
    cases hNew : scopeHas id new with
    | true => simpa [readVar, hOld, hNew] using h
    | false =>
      have equal := drop.2.2 id hOld hNew
      subst id
      simp [readVar, hOld, posGone] at h
      subst expr
      exact False.elim (unused rfl)

private theorem decodeRhs_drop {names old new : List FVarId} {gone : FVarId}
    {n : Nat} {rhs : NatRhs} {expr : DeadLet.Expr}
    (drop : ScopeDrop gone old new) (posGone : position gone names = some n)
    (h : decodeRhs names old rhs = some expr) (unused : ¬ Free expr n) :
    decodeRhs names new rhs = some expr := by
  cases rhs with
  | literal k => exact h
  | alias id => exact readVar_drop drop posGone h unused
  | succ id =>
    cases hId : readVar names old id with
    | none => simp [decodeRhs, hId] at h
    | some a =>
      simp [decodeRhs, hId] at h
      subst expr
      have reduced := readVar_drop drop posGone hId (fun hFree => unused (Or.inl hFree))
      simp [decodeRhs, reduced]
  | add id jd =>
    cases ha : readVar names old id <;> cases hb : readVar names old jd <;>
      simp [decodeRhs, ha, hb] at h
    subst expr
    have ra := readVar_drop drop posGone ha (fun hFree => unused (Or.inl hFree))
    have rb := readVar_drop drop posGone hb (fun hFree => unused (Or.inr hFree))
    simp [decodeRhs, ra, rb]
  | mul id jd =>
    cases ha : readVar names old id <;> cases hb : readVar names old jd <;>
      simp [decodeRhs, ha, hb] at h
    subst expr
    have ra := readVar_drop drop posGone ha (fun hFree => unused (Or.inl hFree))
    have rb := readVar_drop drop posGone hb (fun hFree => unused (Or.inr hFree))
    simp [decodeRhs, ra, rb]
  | sub id jd =>
    cases ha : readVar names old id <;> cases hb : readVar names old jd <;>
      simp [decodeRhs, ha, hb] at h
    subst expr
    have ra := readVar_drop drop posGone ha (fun hFree => unused (Or.inl hFree))
    have rb := readVar_drop drop posGone hb (fun hFree => unused (Or.inr hFree))
    simp [decodeRhs, ra, rb]
  | div id jd =>
    cases ha : readVar names old id <;> cases hb : readVar names old jd <;>
      simp [decodeRhs, ha, hb] at h
    subst expr
    have ra := readVar_drop drop posGone ha (fun hFree => unused (Or.inl hFree))
    have rb := readVar_drop drop posGone hb (fun hFree => unused (Or.inr hFree))
    simp [decodeRhs, ra, rb]
  | mod id jd =>
    cases ha : readVar names old id <;> cases hb : readVar names old jd <;>
      simp [decodeRhs, ha, hb] at h
    subst expr
    have ra := readVar_drop drop posGone ha (fun hFree => unused (Or.inl hFree))
    have rb := readVar_drop drop posGone hb (fun hFree => unused (Or.inr hFree))
    simp [decodeRhs, ra, rb]

private theorem decodeValue_drop {names old new : List FVarId} {gone : FVarId}
    {n : Nat} {rhs : LetValue .pure} {expr : DeadLet.Expr}
    (drop : ScopeDrop gone old new) (posGone : position gone names = some n)
    (h : decodeValue names old rhs = some expr) (unused : ¬ Free expr n) :
    decodeValue names new rhs = some expr := by
  cases c : classify rhs with
  | none => simp [decodeValue, c] at h
  | some decoded =>
    have h' : decodeRhs names old decoded = some expr := by simpa [decodeValue, c] using h
    simpa [decodeValue, c] using decodeRhs_drop drop posGone h' unused

private theorem gate_drop {old new : List FVarId} {gone : FVarId}
    (drop : ScopeDrop gone old new) (decl : LetDecl .pure)
    (gate : ¬(!isNatType decl.type || scopeHas decl.fvarId old) = true) :
    (!isNatType decl.type || scopeHas decl.fvarId new) = false := by
  have typed : isNatType decl.type = true := by
    cases ty : isNatType decl.type <;> simp_all
  cases fresh : scopeHas decl.fvarId new with
  | false => simp [typed]
  | true => exact False.elim (gate (by simp [drop.2.1 _ fresh]))

/-- Removing an earlier binder from scope is safe if no free use survives. -/
private theorem decodeCode_drop (code : Code .pure) {names old new : List FVarId}
    {gone : FVarId} {n : Nat} {expr : DeadLet.Expr}
    (drop : ScopeDrop gone old new) (posGone : position gone names = some n)
    (h : decodeCode names old code = some expr) (unused : ¬ Free expr n) :
    decodeCode names new code = some expr := by
  cases code with
  | «return» id => exact readVar_drop drop posGone h unused
  | «let» decl k =>
    unfold decodeCode at h
    split at h
    · simp at h
    · rename_i gate
      cases pos : position decl.fvarId names with
      | none => simp [pos] at h
      | some index =>
        cases hRhs : decodeValue names old decl.value with
        | none => simp [pos, hRhs] at h
        | some rhs =>
          cases hBody : decodeCode names (decl.fvarId :: old) k with
          | none => simp [pos, hRhs, hBody] at h
          | some body =>
            simp [pos, hRhs, hBody] at h
            subst expr
            have notShadowed : n ≠ index := by
              intro same
              subst index
              have h1 := position_lookup gone names posGone
              have h2 := position_lookup decl.fvarId names pos
              have ids : gone = decl.fvarId := Option.some.inj (h1.symm.trans h2)
              exact gate (by simp [← ids, drop.1])
            have rhs' := decodeValue_drop drop posGone hRhs (fun hf => unused (Or.inl hf))
            have body' := decodeCode_drop k (drop.keep decl.fvarId) posGone hBody
              (fun hf => unused (Or.inr ⟨notShadowed, hf⟩))
            simp [decodeCode, gate_drop drop decl gate, pos, rhs', body']
  | _ => simp [decodeCode] at h
termination_by structural code

private theorem readVar_fixed {names scope : List FVarId} {id : FVarId}
    {expr : DeadLet.Expr} (h : readVar names scope id = some expr) :
    elimDead expr = expr := by
  cases inScope : scopeHas id scope <;> cases pos : position id names <;>
    simp [readVar, inScope, pos] at h
  subst expr
  rfl

private theorem decodeRhs_fixed {names scope : List FVarId} {rhs : NatRhs}
    {expr : DeadLet.Expr} (h : decodeRhs names scope rhs = some expr) :
    elimDead expr = expr := by
  cases rhs with
  | literal n =>
    simp [decodeRhs] at h
    subst expr
    rfl
  | alias id => exact readVar_fixed h
  | succ id =>
    cases e : readVar names scope id <;> simp [decodeRhs, e] at h
    subst expr
    simp [elimDead, readVar_fixed e]
  | add id jd =>
    cases ha : readVar names scope id <;> cases hb : readVar names scope jd <;>
      simp [decodeRhs, ha, hb] at h
    subst expr
    simp [elimDead, readVar_fixed ha, readVar_fixed hb]
  | mul id jd =>
    cases ha : readVar names scope id <;> cases hb : readVar names scope jd <;>
      simp [decodeRhs, ha, hb] at h
    subst expr
    simp [elimDead, readVar_fixed ha, readVar_fixed hb]
  | sub id jd =>
    cases ha : readVar names scope id <;> cases hb : readVar names scope jd <;>
      simp [decodeRhs, ha, hb] at h
    subst expr
    simp [elimDead, readVar_fixed ha, readVar_fixed hb]
  | div id jd =>
    cases ha : readVar names scope id <;> cases hb : readVar names scope jd <;>
      simp [decodeRhs, ha, hb] at h
    subst expr
    simp [elimDead, readVar_fixed ha, readVar_fixed hb]
  | mod id jd =>
    cases ha : readVar names scope id <;> cases hb : readVar names scope jd <;>
      simp [decodeRhs, ha, hb] at h
    subst expr
    simp [elimDead, readVar_fixed ha, readVar_fixed hb]

private theorem decodeValue_fixed {names scope : List FVarId} {rhs : LetValue .pure}
    {expr : DeadLet.Expr} (h : decodeValue names scope rhs = some expr) :
    elimDead expr = expr := by
  cases c : classify rhs with
  | none => simp [decodeValue, c] at h
  | some decoded => exact decodeRhs_fixed (rhs := decoded) (by simpa [decodeValue, c] using h)

/-- Total, opt-in producer on the same fragment as the checker. It retains
original native declarations; no output declarations are synthesized. -/
def produceCode (names scope : List FVarId) :
    Code .pure → Option (Code .pure × DeadLet.Expr)
  | .return id => do
    return (.return id, ← readVar names scope id)
  | .let decl k => do
    if !isNatType decl.type || scopeHas decl.fvarId scope then none
    else
      let x ← position decl.fvarId names
      let rhs ← decodeValue names scope decl.value
      let (out, body) ← produceCode names (decl.fvarId :: scope) k
      if Free body x then some (.let decl out, .letE x rhs body)
      else some (out, body)
  | _ => none

private theorem produceCode_complete (code : Code .pure) {names scope : List FVarId}
    {expr : DeadLet.Expr} (h : decodeCode names scope code = some expr) :
    ∃ out, produceCode names scope code = some (out, elimDead expr) ∧
      decodeCode names scope out = some (elimDead expr) := by
  cases code with
  | «return» id =>
    change readVar names scope id = some expr at h
    cases hScope : scopeHas id scope <;> cases hPos : position id names <;>
      simp [readVar, hScope, hPos] at h
    subst expr
    exact ⟨.return id, by simp [produceCode, readVar, hScope, hPos, elimDead],
      by simp [decodeCode, readVar, hScope, hPos, elimDead]⟩
  | «let» decl k =>
    unfold decodeCode at h
    split at h
    · simp at h
    · rename_i gate
      cases pos : position decl.fvarId names with
      | none => simp [pos] at h
      | some index =>
        cases hRhs : decodeValue names scope decl.value with
        | none => simp [pos, hRhs] at h
        | some rhs =>
          cases hBody : decodeCode names (decl.fvarId :: scope) k with
          | none => simp [pos, hRhs, hBody] at h
          | some body =>
            simp [pos, hRhs, hBody] at h
            subst expr
            obtain ⟨out, built, decoded⟩ := produceCode_complete k hBody
            by_cases live : Free (elimDead body) index
            · refine ⟨.let decl out, ?_, ?_⟩
              · simp [produceCode, gate, pos, hRhs, built, elimDead, decodeValue_fixed hRhs, live]
              · simp [decodeCode, gate, pos, hRhs, decoded, elimDead, decodeValue_fixed hRhs, live]
            · refine ⟨out, ?_, ?_⟩
              · simp [produceCode, gate, pos, hRhs, built, elimDead, live]
              · simpa [elimDead, live] using
                  decodeCode_drop out (ScopeDrop.head decl.fvarId scope) pos decoded live
  | _ => simp [decodeCode] at h
termination_by structural code

/-- Exactly the existing checker's input domain: identity must decode on
both sides. This predicate does not require an optimizer to remove anything. -/
def Supported (input : Code .pure) : Prop :=
  ∃ expr, decodePair input input = some (expr, expr)

/-- Produce native code with a total algorithm. Return `none` outside the
supported fragment. This is not Lean's upstream `Decl.elimDeadVars`. -/
def produceAccepted (input : Code .pure) : Option (Code .pure) := do
  let names ← binderIds input
  if unique names then
    return (← produceCode names [] input).1
  else none

/-- Every supported input produces a native output accepted by the
unchanged checker, without executing the validator as a fallback. -/
theorem produceAccepted_complete (input : Code .pure) (h : Supported input) :
    ∃ out, produceAccepted input = some out ∧ checkPassResult input out = true := by
  obtain ⟨expr, hPair⟩ := h
  unfold decodePair at hPair
  cases hNames : binderIds input <;> simp [hNames] at hPair
  rename_i names
  obtain ⟨valid, hPair⟩ := hPair
  cases hDec : decodeCode names [] input <;> simp [hDec] at hPair
  subst expr
  obtain ⟨out, built, decoded⟩ := produceCode_complete input hDec
  exact ⟨out, by simp [produceAccepted, hNames, valid, built],
    by simp [checkPassResult, decodePair, hNames, valid, hDec, decoded]⟩

private theorem produceCode_input (code : Code .pure) (names scope : List FVarId)
    (built : (produceCode names scope code).isSome = true) :
    (decodeCode names scope code).isSome = true := by
  cases code with
  | «return» id =>
    cases h : readVar names scope id <;> simp [produceCode, decodeCode, h] at *
  | «let» decl k =>
    by_cases blocked : (!isNatType decl.type || scopeHas decl.fvarId scope) = true
    · simp [produceCode, blocked] at built
    · cases pos : position decl.fvarId names with
      | none => simp [produceCode, blocked, pos] at built
      | some index =>
        cases hr : decodeValue names scope decl.value with
        | none => simp [produceCode, blocked, pos, hr] at built
        | some rhs =>
          cases done : produceCode names (decl.fvarId :: scope) k with
          | none => simp [produceCode, blocked, pos, hr, done] at built
          | some result =>
            have ok := produceCode_input k names (decl.fvarId :: scope) (by simp [done])
            cases hk : decodeCode names (decl.fvarId :: scope) k <;>
              simp [decodeCode, blocked, pos, hr, hk] at *
  | _ => simp [produceCode] at built
termination_by structural code

/-- The producer's domain is exactly the original checker input fragment. -/
theorem produceAccepted_domain (input : Code .pure) :
    (produceAccepted input).isSome = true ↔ Supported input := by
  constructor
  · intro built
    cases hNames : binderIds input with
    | none => simp [produceAccepted, hNames] at built
    | some names =>
      by_cases uniqueNames : unique names = true
      · have inner : (produceCode names [] input).isSome = true := by
          cases done : produceCode names [] input <;>
            simp [produceAccepted, hNames, uniqueNames, done] at *
        have dom := produceCode_input input names [] inner
        cases dec : decodeCode names [] input <;> simp [dec] at dom
        rename_i expr
        exact ⟨expr, by simp [decodePair, hNames, uniqueNames, dec]⟩
      · simp [produceAccepted, hNames, uniqueNames] at built
  · intro h
    obtain ⟨out, built, _⟩ := produceAccepted_complete input h
    simp [built]

/-- Stronger than existence: the produced output is accepted and both
native evaluations return one and the same defined value. -/
theorem produceAccepted_preserves (input : Code .pure) (env : NativeEnv)
    (h : Supported input) :
    ∃ out n, produceAccepted input = some out ∧ checkPassResult input out = true ∧
      evalNative env input = some n ∧ evalNative env out = some n := by
  obtain ⟨out, produced, accepted⟩ := produceAccepted_complete input h
  obtain ⟨n, before, after⟩ := checkPassResult_native input out env accepted
  exact ⟨out, n, produced, accepted, before, after⟩

/-! Parameterized bodies use the same numbering and scope on both sides.
Parameters are immutable and are never included in the dead-let traversal. -/

def parameterIds (params : Array (Param .pure)) : List FVarId :=
  params.toList.map (·.fvarId)

def openNames (params : Array (Param .pure)) (input : Code .pure) :
    Option (List FVarId) := do
  let locals ← binderIds input
  let names := parameterIds params ++ locals
  if params.all (fun p => isNatType p.type) && unique names then some names
  else none

def decodeOpenPair (params : Array (Param .pure)) (input output : Code .pure) :
    Option (DeadLet.Expr × DeadLet.Expr) := do
  let names ← openNames params input
  let a ← decodeCode names (parameterIds params) input
  let b ← decodeCode names (parameterIds params) output
  return (a, b)

def checkOpenResult (params : Array (Param .pure)) (input output : Code .pure) : Bool :=
  match decodeOpenPair params input output with
  | some (a, b) => decide (b = elimDead a)
  | none => false

theorem checkOpenResult_sound (params : Array (Param .pure)) (input output : Code .pure)
    (accepted : checkOpenResult params input output = true) :
    ∃ a b, decodeOpenPair params input output = some (a, b) ∧
      (∀ env, eval b env = eval a env) ∧ LiveNormal b ∧ elimDead b = b := by
  cases h : decodeOpenPair params input output with
  | none => simp [checkOpenResult, h] at accepted
  | some pair =>
    rcases pair with ⟨a, b⟩
    have eq : b = elimDead a := by simpa [checkOpenResult, h] using accepted
    subst b
    exact ⟨a, elimDead a, rfl, elimDead_correct a, elimDead_normal a, elimDead_idempotent a⟩

theorem openSupported_decodes (params : Array (Param .pure)) (input : Code .pure)
    (supported : ∃ expr, decodeOpenPair params input input = some (expr, expr)) :
    (params.all (fun p => isNatType p.type) = true) ∧
      ∃ names e, decodeCode names (parameterIds params) input = some e := by
  obtain ⟨expr, pair⟩ := supported
  unfold decodeOpenPair at pair
  cases hn : openNames params input with
  | none => simp [hn] at pair
  | some names =>
    have typed : params.all (fun p => isNatType p.type) = true := by
      unfold openNames at hn
      cases ids : binderIds input <;> simp [ids] at hn
      simpa using hn.1.1
    cases hd : decodeCode names (parameterIds params) input with
    | none => simp [hn, hd] at pair
    | some e => exact ⟨typed, names, e, hd⟩

/-- Arbitrary parameter assignments, not a sampled set of concrete arguments. -/
theorem checkOpenResult_native (params : Array (Param .pure))
    (input output : Code .pure) (env : NativeEnv)
    (accepted : checkOpenResult params input output = true) :
    ∃ n, evalNative env input = some n ∧ evalNative env output = some n := by
  obtain ⟨a, b, hPair, agrees, _, _⟩ := checkOpenResult_sound params input output accepted
  unfold decodeOpenPair at hPair
  cases hNames : openNames params input <;> simp [hNames] at hPair
  rename_i names
  cases ha : decodeCode names (parameterIds params) input <;>
    cases hb : decodeCode names (parameterIds params) output <;> simp [ha, hb] at hPair
  obtain ⟨rfl, rfl⟩ := hPair
  let model : DeadLet.Env := fun i => (names[i]?.map env).getD 0
  refine ⟨eval _ model, decodeCode_correct input (agree_init names env) ha, ?_⟩
  rw [decodeCode_correct output (agree_init names env) hb, agrees model]

def OpenSupported (params : Array (Param .pure)) (input : Code .pure) : Prop :=
  ∃ expr, decodeOpenPair params input input = some (expr, expr)

def produceOpen (params : Array (Param .pure)) (input : Code .pure) :
    Option (Code .pure) := do
  let names ← openNames params input
  return (← produceCode names (parameterIds params) input).1

theorem produceOpen_complete (params : Array (Param .pure)) (input : Code .pure)
    (supported : OpenSupported params input) :
    ∃ out, produceOpen params input = some out ∧ checkOpenResult params input out = true := by
  obtain ⟨expr, hPair⟩ := supported
  unfold decodeOpenPair at hPair
  cases hNames : openNames params input <;> simp [hNames] at hPair
  rename_i names
  cases hDec : decodeCode names (parameterIds params) input <;> simp [hDec] at hPair
  subst expr
  obtain ⟨out, built, decoded⟩ := produceCode_complete input hDec
  exact ⟨out, by simp [produceOpen, hNames, built],
    by simp [checkOpenResult, decodeOpenPair, hNames, hDec, decoded]⟩

theorem produceOpen_domain (params : Array (Param .pure)) (input : Code .pure) :
    (produceOpen params input).isSome = true ↔ OpenSupported params input := by
  constructor
  · intro built
    cases hNames : openNames params input with
    | none => simp [produceOpen, hNames] at built
    | some names =>
      have inner : (produceCode names (parameterIds params) input).isSome = true := by
        cases done : produceCode names (parameterIds params) input <;>
          simp [produceOpen, hNames, done] at *
      have dom := produceCode_input input names (parameterIds params) inner
      cases dec : decodeCode names (parameterIds params) input <;> simp [dec] at dom
      rename_i expr
      exact ⟨expr, by simp [decodeOpenPair, hNames, dec]⟩
  · intro h
    obtain ⟨out, built, _⟩ := produceOpen_complete params input h
    simp [built]

theorem produceOpen_preserves (params : Array (Param .pure)) (input : Code .pure)
    (supported : OpenSupported params input) :
    ∃ out, produceOpen params input = some out ∧ checkOpenResult params input out = true ∧
      ∀ env, ∃ n, evalNative env input = some n ∧ evalNative env out = some n := by
  obtain ⟨out, built, checked⟩ := produceOpen_complete params input supported
  exact ⟨out, built, checked, fun env => checkOpenResult_native params input out env checked⟩

end LeanInLean.LCNFBridge
