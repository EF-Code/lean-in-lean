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
  | key :: keys => if id == key then some 0 else Nat.succ <$> position id keys

private def readVar (names scope : List FVarId) (id : FVarId) :
    Option DeadLet.Expr := do
  if !scope.contains id then none
  else return .var (← position id names)

private def decodeValue (names scope : List FVarId) :
    LetValue .pure → Option DeadLet.Expr
  | .lit (.nat n) => some (.lit n)
  | .fvar id args => if args.isEmpty then readVar names scope id else none
  | .const fn levels args _ => do
    if !levels.isEmpty then none
    else
      match args.toList with
      | [] =>
        if fn == ``Nat.zero then some (.lit 0) else none
      | [.fvar x] =>
        if fn == ``Nat.succ then
          return .add (← readVar names scope x) (.lit 1)
        else none
      | [.fvar a, .fvar b] =>
        if fn == ``Nat.add then
          return .add (← readVar names scope a) (← readVar names scope b)
        else none
      | _ => none
  | _ => none

private def decodeCode (names scope : List FVarId) :
    Code .pure → Option DeadLet.Expr
  | .return id => readVar names scope id
  | .let decl k => do
    if decl.type != mkConst ``Nat || scope.contains decl.fvarId then none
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

end LeanInLean.LCNFBridge
