import LeanInLean

open Lean Lean.Compiler.LCNF LeanInLean.LCNFBridge

private def literal (name : Name) (v : Nat) : LetDecl .pure :=
  { fvarId := ⟨name⟩, binderName := name, type := mkConst ``Nat, value := .lit (.nat v) }

private def binary (name fn : Name) (a b : LetDecl .pure) : LetDecl .pure :=
  { fvarId := ⟨name⟩, binderName := name, type := mkConst ``Nat,
    value := .const fn [] #[.fvar a.fvarId, .fvar b.fvarId] }

private def a := literal `arith.a 9
private def b := literal `arith.b 0
private def product := binary `arith.product ``Nat.mul a b
private def sub := binary `arith.sub ``Nat.sub b a
private def div := binary `arith.div ``Nat.div a b
private def mod := binary `arith.mod ``Nat.mod a b
private def dead := binary `arith.dead ``Nat.mul sub product
private def input : Code .pure :=
  .let a (.let b (.let product (.let sub (.let div (.let mod (.let dead (.return mod.fvarId)))))))
private def output : Code .pure := .let a (.let b (.let mod (.return mod.fvarId)))

-- Explicit expected results do not compare two implementations of the same expression.
example : evalRhs (fun id => if id.name = a.fvarId.name then 9 else 0) (.mul a.fvarId b.fvarId) = 0 := by decide +kernel
example : evalRhs (fun id => if id.name = a.fvarId.name then 9 else 0) (.sub b.fvarId a.fvarId) = 0 := by decide +kernel
example : evalRhs (fun id => if id.name = a.fvarId.name then 9 else 0) (.div a.fvarId b.fvarId) = 0 := by decide +kernel
example : evalRhs (fun id => if id.name = a.fvarId.name then 9 else 0) (.mod a.fvarId b.fvarId) = 9 := by decide +kernel
example : checkPassResult input output = true := by decide +kernel
example : evalNative (fun _ => 111) input = some 9 := by decide +kernel
example : evalNative (fun _ => 222) output = some 9 := by decide +kernel
example (env : NativeEnv) : ∃ n, evalNative env input = some n ∧ evalNative env output = some n :=
  checkPassResult_native input output env (by decide +kernel)
example : ∃ x y, decodePair input output = some (x,y) ∧
    LeanInLean.DeadLet.LiveNormal y ∧ LeanInLean.DeadLet.elimDead y = y :=
  checkPassResult_normal_form input output (by decide +kernel)

#print axioms LeanInLean.DeadLet.elimDead_correct
#print axioms LeanInLean.DeadLet.elimDead_normal
#print axioms LeanInLean.DeadLet.elimDead_idempotent
#print axioms LeanInLean.LCNFBridge.checkPassResult_normal_form
#print axioms LeanInLean.LCNFBridge.produceAccepted_preserves
#print axioms LeanInLean.CompilerPlan.build_sound
#print axioms LeanInLean.ContextGuard.guardedPlan_domain
