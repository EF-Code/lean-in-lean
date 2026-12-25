module

public import Init

@[expose] public section

/-! Dead-let elimination for a total, pure language with lexical shadowing. -/

namespace LeanInLean.DeadLet

inductive Expr where
  | lit (value : Nat)
  | var (name : Nat)
  | add (left right : Expr)
  | mul (left right : Expr)
  | sub (left right : Expr)
  | div (left right : Expr)
  | mod (left right : Expr)
  | letE (name : Nat) (rhs body : Expr)
  deriving Repr, DecidableEq

abbrev Env := Nat → Nat

def bind (env : Env) (name value : Nat) : Env :=
  fun x => if x = name then value else env x

def eval : Expr → Env → Nat
  | .lit n, _ => n
  | .var x, env => env x
  | .add a b, env => eval a env + eval b env
  | .mul a b, env => eval a env * eval b env
  | .sub a b, env => eval a env - eval b env
  | .div a b, env => eval a env / eval b env
  | .mod a b, env => eval a env % eval b env
  | .letE x rhs body, env => eval body (bind env x (eval rhs env))

/-- A name bound in a let body can still occur free in its right-hand side. -/
def Free : Expr → Nat → Prop
  | .lit _, _ => False
  | .var x, y => y = x
  | .add a b, y => Free a y ∨ Free b y
  | .mul a b, y => Free a y ∨ Free b y
  | .sub a b, y => Free a y ∨ Free b y
  | .div a b, y => Free a y ∨ Free b y
  | .mod a b, y => Free a y ∨ Free b y
  | .letE x rhs body, y => Free rhs y ∨ (y ≠ x ∧ Free body y)

def decFree : (e : Expr) → (x : Nat) → Decidable (Free e x)
  | .lit _, _ => isFalse id
  | .var _, _ => inferInstanceAs (Decidable (_ = _))
  | .add a b, x =>
      letI := decFree a x
      letI := decFree b x
      inferInstanceAs (Decidable (Free a x ∨ Free b x))
  | .mul a b, x =>
      letI := decFree a x
      letI := decFree b x
      inferInstanceAs (Decidable (Free a x ∨ Free b x))
  | .sub a b, x =>
      letI := decFree a x
      letI := decFree b x
      inferInstanceAs (Decidable (Free a x ∨ Free b x))
  | .div a b, x =>
      letI := decFree a x
      letI := decFree b x
      inferInstanceAs (Decidable (Free a x ∨ Free b x))
  | .mod a b, x =>
      letI := decFree a x
      letI := decFree b x
      inferInstanceAs (Decidable (Free a x ∨ Free b x))
  | .letE x rhs body, y =>
      letI := decFree rhs y
      letI := decFree body y
      inferInstanceAs (Decidable (Free rhs y ∨ (y ≠ x ∧ Free body y)))

instance (e : Expr) (x : Nat) : Decidable (Free e x) := decFree e x

theorem eval_congr (e : Expr) (a b : Env)
    (agree : ∀ x, Free e x → a x = b x) :
    eval e a = eval e b := by
  induction e generalizing a b with
  | lit n => rfl
  | var x => exact agree x rfl
  | add l r ihl ihr =>
      simp only [eval]
      rw [ihl a b (fun x h => agree x (Or.inl h)),
          ihr a b (fun x h => agree x (Or.inr h))]
  | mul l r ihl ihr =>
      simp only [eval]
      rw [ihl a b (fun x h => agree x (Or.inl h)),
          ihr a b (fun x h => agree x (Or.inr h))]
  | sub l r ihl ihr =>
      simp only [eval]
      rw [ihl a b (fun x h => agree x (Or.inl h)),
          ihr a b (fun x h => agree x (Or.inr h))]
  | div l r ihl ihr =>
      simp only [eval]
      rw [ihl a b (fun x h => agree x (Or.inl h)),
          ihr a b (fun x h => agree x (Or.inr h))]
  | mod l r ihl ihr =>
      simp only [eval]
      rw [ihl a b (fun x h => agree x (Or.inl h)),
          ihr a b (fun x h => agree x (Or.inr h))]
  | letE x rhs body ihr ihb =>
      have hr : eval rhs a = eval rhs b :=
        ihr a b (fun y h => agree y (Or.inl h))
      simp only [eval, hr]
      apply ihb
      intro y h
      by_cases hxy : y = x
      · simp [bind, hxy]
      · exact (by simpa only [bind, ite_eq_right hxy] using agree y (Or.inr ⟨hxy, h⟩))

theorem eval_bind_unused (e : Expr) (env : Env) (x value : Nat)
    (unused : ¬ Free e x) : eval e (bind env x value) = eval e env := by
  apply eval_congr
  intro y h
  have hy : y ≠ x := fun eq => unused (eq ▸ h)
  simp [bind, hy]

/-- Optimize the body before checking liveness, so dead chains can disappear. -/
def elimDead : Expr → Expr
  | .lit n => .lit n
  | .var x => .var x
  | .add a b => .add (elimDead a) (elimDead b)
  | .mul a b => .mul (elimDead a) (elimDead b)
  | .sub a b => .sub (elimDead a) (elimDead b)
  | .div a b => .div (elimDead a) (elimDead b)
  | .mod a b => .mod (elimDead a) (elimDead b)
  | .letE x rhs body =>
      let body' := elimDead body
      if Free body' x then .letE x (elimDead rhs) body' else body'

theorem elimDead_correct (e : Expr) (env : Env) :
    eval (elimDead e) env = eval e env := by
  induction e generalizing env with
  | lit n => rfl
  | var x => rfl
  | add a b iha ihb => simp only [elimDead, eval, iha, ihb]
  | mul a b iha ihb => simp only [elimDead, eval, iha, ihb]
  | sub a b iha ihb => simp only [elimDead, eval, iha, ihb]
  | div a b iha ihb => simp only [elimDead, eval, iha, ihb]
  | mod a b iha ihb => simp only [elimDead, eval, iha, ihb]
  | letE x rhs body ihr ihb =>
      simp only [elimDead]
      split
      · simp only [eval, ihr, ihb]
      · rename_i unused
        calc
          eval (elimDead body) env =
              eval (elimDead body) (bind env x (eval rhs env)) :=
            (eval_bind_unused (elimDead body) env x (eval rhs env) unused).symm
          _ = eval body (bind env x (eval rhs env)) := ihb _
          _ = eval (.letE x rhs body) env := rfl

/-- Every let that remains has a free use in its recursively optimized body. -/
def LiveNormal : Expr → Prop
  | .lit _ => True
  | .var _ => True
  | .add a b | .mul a b | .sub a b | .div a b | .mod a b =>
      LiveNormal a ∧ LiveNormal b
  | .letE x rhs body => LiveNormal rhs ∧ LiveNormal body ∧ Free body x

theorem elimDead_normal (e : Expr) : LiveNormal (elimDead e) := by
  induction e with
  | lit | var => trivial
  | add a b ha hb | mul a b ha hb | sub a b ha hb | div a b ha hb | mod a b ha hb =>
      exact ⟨ha, hb⟩
  | letE x rhs body hr hb =>
      simp only [elimDead]
      split
      · rename_i live
        exact ⟨hr, hb, live⟩
      · exact hb

theorem elimDead_eq_self_of_normal (e : Expr) (h : LiveNormal e) : elimDead e = e := by
  induction e with
  | lit | var => rfl
  | add a b ha hb | mul a b ha hb | sub a b ha hb | div a b ha hb | mod a b ha hb =>
      simp only [elimDead, ha h.1, hb h.2]
  | letE x rhs body hr hb =>
      have r := hr h.1
      have b := hb h.2.1
      simp [elimDead, r, b, h.2.2]

/-- A second optimization of the model cannot remove another binding. -/
theorem elimDead_idempotent (e : Expr) : elimDead (elimDead e) = elimDead e :=
  elimDead_eq_self_of_normal _ (elimDead_normal e)

example :
    elimDead (.letE 0 (.lit 5) (.letE 1 (.var 0) (.lit 7))) = .lit 7 := by
  decide

example :
    eval (elimDead (.letE 0 (.lit 2) (.letE 0 (.add (.var 0) (.lit 3)) (.var 0))))
      (fun _ => 0) = 5 := by
  decide

end LeanInLean.DeadLet
