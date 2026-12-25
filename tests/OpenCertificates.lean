import LeanInLean
import Lean.Compiler.LCNF.Passes

open Lean Lean.Compiler.LCNF LeanInLean.LCNFBridge LeanInLean.CompilerPlan
open LeanInLean.ContextGuard LeanInLean.ScheduledElimDead

private def param (n : Name) : Param .pure :=
  { fvarId := ⟨n⟩, binderName := n, type := mkConst ``Nat, borrow := false }
private def a := param `a
private def b := param `b
private def ps := #[a,b]
private def binary (n fn : Name) (x y : FVarId) : LetDecl .pure :=
  { fvarId := ⟨n⟩, binderName := n, type := mkConst ``Nat,
    value := .const fn [] #[.fvar x, .fvar y] }
private def prod := binary `prod ``Nat.mul a.fvarId b.fvarId
private def dead := binary `dead ``Nat.div a.fvarId b.fvarId
private def delta := binary `delta ``Nat.sub prod.fvarId a.fvarId
private def result := binary `result ``Nat.mod delta.fvarId b.fvarId
private def body : Code .pure :=
  .let prod (.let dead (.let delta (.let result (.return result.fvarId))))
private def optimized : Code .pure :=
  .let prod (.let delta (.let result (.return result.fvarId)))
private def env (x y : Nat) : NativeEnv :=
  fun id => if id == a.fvarId then x else if id == b.fvarId then y else 999

example : checkOpenResult ps body optimized = true := by decide +kernel
example : evalNative (env 7 3) optimized = some 2 := by decide +kernel
example : evalNative (env 7 0) optimized = some 0 := by decide +kernel
example (ρ : NativeEnv) : ∃ n, evalNative ρ body = some n ∧ evalNative ρ optimized = some n :=
  checkOpenResult_native ps body optimized ρ (by decide +kernel)
example : (produceOpen ps body).isSome = true := by decide +kernel
example : checkOpenResult ps (.let dead (.return a.fvarId)) (.return a.fvarId) = true := by decide +kernel
example : (produceOpen #[a,a] body).isNone = true := by decide +kernel
example : (produceOpen #[a,{ b with type := mkConst ``Bool }] body).isNone = true := by decide +kernel
example : (produceOpen #[a] body).isNone = true := by decide +kernel
example : (produceOpen ps (.let { dead with fvarId := a.fvarId } (.return b.fvarId))).isNone = true :=
  by decide +kernel
example : (produceOpen ps (.return prod.fvarId)).isNone = true := by decide +kernel
example : (produceOpen ps (.let delta (.let prod (.return delta.fvarId)))).isNone = true :=
  by decide +kernel
example : checkOpenResult ps body (.let prod (.let delta (.let { result with
    value := .const ``Nat.mod [] #[.fvar b.fvarId, .fvar delta.fvarId] } (.return result.fvarId)))) = false :=
  by decide +kernel
example : exactParam a { a with borrow := true } = false := by decide +kernel
example : exactParam a { a with binderName := `different } = false := by decide +kernel
example : exactParam a { a with type := mkConst ``Bool } = false := by decide +kernel

#print axioms checkOpenResult_sound
#print axioms checkOpenResult_native
#print axioms produceOpen_domain
#print axioms produceOpen_preserves
#print axioms buildOpen_context_realizes
#print axioms guardedOpenPlan_sound
#print axioms guardedOpenPlan_domain
#print axioms runOpenWithContext_admitted

private def observe (decl : Decl .pure) : CompilerM (Decl .pure) := do
  if decl.name != `openArithmeticFixture && decl.name != `openReturnFixture then
    return decl
  let .code code := decl.value | throwError "expected a native code body"
  let before : CompilerM.State ← get
  let some plan := guardedOpenPlan before.lctx decl.params code
    | throwError m!"open gate failed: params={checkParams before.lctx decl.params}, lets={checkContext before.lctx code}, model={(buildOpen decl.params code).isSome}, {← ppDecl decl}"
  unless decl.params.size == 2 do throwError "wrong parameter count"
  unless !plan.erase.isEmpty do throwError "no removal"
  let altered := decl.params.modify 0 fun p => { p with borrow := !p.borrow }
  unless (guardedOpenPlan before.lctx altered code).isNone do throwError "accepted stale parameter"
  unless (guardedOpenPlan before.lctx #[decl.params[0]!, decl.params[0]!] code).isNone do
    throwError "accepted duplicate parameter"
  let out ← runOpen decl
  let .code result := out.value | throwError "missing transformed body"
  let after : CompilerM.State ← get
  unless result == plan.output && out.params == decl.params do throwError "different output/signature"
  unless checkParams after.lctx out.params && checkContext after.lctx result do
    throwError "broken context"
  for gone in plan.erase do
    unless (after.lctx.letDeclsPure[gone.fvarId]?).isNone do throwError "erased let survived"
  logInfo m!"Open native pass: {decl.name}, {decl.params.size} parameters, {List.length (bindings code)} → {List.length (bindings result)} lets"
  return out

@[cpass] meta def installOpenTest : PassInstaller :=
  { phase := .base
    install := fun passes => do
      let installed ← installOpenAfterInit.install passes
      let some i := installed.findIdx? (·.name == `leanInLeanCertifiedOpen)
        | throwError "missing open pass"
      unless i > 0 && installed[i-1]!.name == `init do throwError "incorrect checkpoint"
      return installed.modify i fun p =>
        { Pass.mkPerDeclaration p.name .base observe p.occurrence with
          shouldAlwaysRunCheck := p.shouldAlwaysRunCheck } }

def openArithmeticFixture (x y : Nat) : Nat :=
  let _unused := Nat.div x y
  let z := Nat.mul x y
  let w := Nat.sub z x
  Nat.mod w y

def openReturnFixture (x y : Nat) : Nat :=
  let _unused := Nat.mul x y
  x

def boundaryValues : List Nat := [0,1,2,3,7,255,65536,2^64,2^127+17]
def checkRuntime : IO Unit := do
  let mut count := 0
  for x in boundaryValues do
    for y in boundaryValues do
      let expected := ((x*y)-x)%y
      unless openArithmeticFixture x y == expected && openReturnFixture x y == x do
        throw <| IO.userError "compiled open function mismatch"
      unless evalNative (env x y) body == some expected &&
          evalNative (env x y) optimized == some expected do
        throw <| IO.userError "native model mismatch"
      count := count + 1
  IO.println s!"{count} independent parameter pairs, two genuine compiled functions and two direct native evaluations matched"

#eval checkRuntime
