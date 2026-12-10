import LeanInLean.LCNFBridge
import Lean.Compiler.LCNF.ToLCNF
import Lean.Compiler.LCNF.PrettyPrinter

namespace LeanInLean.PassTests

open Lean Lean.Compiler.LCNF LeanInLean.LCNFBridge

private def newLet (value : LetValue .pure) : CompilerM (LetDecl .pure) :=
  mkLetDecl `x (mkConst ``Nat) value

private def applyUpstream (input : Code .pure) : CompilerM (Code .pure) := do
  let decl : Decl .pure := {
    name := `fixture
    levelParams := []
    type := mkConst ``Nat
    params := #[]
    value := .code input
    inlineAttr? := none
  }
  match (← decl.elimDeadVars).value with
  | .code result => return result
  | _ => throwError "upstream pass returned a non-code declaration"

private def countLets : Code .pure → Nat
  | .let _ k => 1 + countLets k
  | _ => 0

private def fixture (i : Nat) : CompilerM (Code .pure × Nat) := do
  let a ← newLet (.lit (.nat i))
  let b ← newLet (.lit (.nat (i+2)))
  let c ← newLet (.const ``Nat.add [] #[.fvar a.fvarId, .fvar b.fvarId])
  let d ← newLet (.fvar c.fvarId #[])
  let keep := #[a.fvarId,b.fvarId,c.fvarId,d.fvarId][i % 4]!
  let needed := #[1,1,3,4][i % 4]!
  return (.let a (.let b (.let c (.let d (.return keep)))), needed)

private def runFixtures : CompilerM Unit := do
  for i in List.range 256 do
    let (input, liveCount) ← fixture i
    let output ← applyUpstream input
    unless checkPassResult input output do
      throwError "real ElimDead rejected on fixture {i}"
    unless countLets output == liveCount do
      throwError "unexpected liveness result on fixture {i}"
  logInfo "ElimDead: 256 constructed LCNF fixtures accepted"

/-- Fixed generator; only earlier declarations can be dependencies. -/
private def next (seed : Nat) : Nat :=
  (1664525 * seed + 1013904223) % 4294967296

private def buildGraph (seed : Nat) : CompilerM (Code .pure) := do
  let mut state := seed
  let mut decls : Array (LetDecl .pure) := #[← newLet (.lit (.nat seed))]
  for _ in List.range (4 + seed % 20) do
    state := next state
    let x := decls[state % decls.size]!.fvarId
    state := next state
    let y := decls[state % decls.size]!.fvarId
    state := next state
    let rhs : LetValue .pure := match (state / 16) % 4 with
      | 0 => .lit (.nat (state % 101))
      | 1 => .fvar x #[]
      | 2 => .const ``Nat.succ [] #[.fvar x]
      | _ => .const ``Nat.add [] #[.fvar x, .fvar y]
    decls := decls.push (← newLet rhs)
  let result := decls[next state % decls.size]!.fvarId
  return decls.foldr (fun decl k => .let decl k) (.return result)

private def runGraphs : CompilerM Unit := do
  let mut removed := 0
  for i in List.range 512 do
    let input ← buildGraph (i+1)
    let output ← applyUpstream input
    unless checkPassResult input output do
      throwError "real ElimDead rejected on dependency graph {i}"
    removed := removed + (countLets input - countLets output)
  unless removed > 0 do throwError "dependency fixtures did not exercise deletion"
  logInfo m!"ElimDead: 512 generated dependency graphs accepted ({removed} bindings removed)"

private def testRejects : CompilerM Unit := do
  let a ← newLet (.lit (.nat 4))
  let b ← newLet (.lit (.nat 9))
  let input : Code .pure := .let a (.let b (.return a.fvarId))
  unless checkPassResult input (.let a (.return a.fvarId)) do
    throwError "positive control rejected"
  let changed := { a with value := LetValue.lit (.nat 5) }
  let duplicate : Code .pure := .let a (.let a (.return a.fvarId))
  let returnB : Code .pure := .let a (.let b (.return b.fvarId))
  let early ← newLet (.fvar b.fvarId #[])
  let forwardRef : Code .pure := .let early (.let b (.return early.fvarId))
  let alteredType := { a with type := mkConst ``Bool }
  let str ← newLet (.lit (.str "unsupported"))
  let unknownName ← newLet (.const ``Nat.mul [] #[.fvar a.fvarId, .fvar a.fvarId])
  let rejected : List (String × Code .pure × Code .pure) := [
    ("unoptimized", input, input),
    ("changed live value", input, .let changed (.return a.fvarId)),
    ("duplicate input binder", duplicate, .let a (.return a.fvarId)),
    ("changed return", returnB, .let a (.return a.fvarId)),
    ("changed type", input, .let alteredType (.return a.fvarId)),
    ("unbound output", input, .return a.fvarId),
    ("forward reference", forwardRef, forwardRef),
    ("new output binder", input, .let early (.return early.fvarId)),
    ("unsupported literal", .let str (.return str.fvarId), .let str (.return str.fvarId)),
    ("unsupported primitive",
      .let a (.let unknownName (.return unknownName.fvarId)),
      .let a (.let unknownName (.return unknownName.fvarId)))]
  for (caseName, x, y) in rejected do
    if checkPassResult x y then throwError "unexpected certificate: {caseName}"
  logInfo "ElimDead: 10 negative controls rejected"

private def natConstructors : Nat → Lean.Expr
  | 0 => mkConst ``Nat.zero
  | i+1 => mkApp (mkConst ``Nat.succ) (natConstructors i)

private def runLowered : CompilerM Unit := do
  for i in List.range 16 do
    let nat := mkConst ``Nat
    let sum := mkApp2 (mkConst ``Nat.add) (.bvar 0) (.bvar 0)
    let e := Lean.Expr.letE `spare nat (natConstructors i)
      (.letE `keep nat (natConstructors (i+2)) sum false) true
    let before ← toLCNF e nat
    let after ← applyUpstream before
    unless checkPassResult before after do
      throwError "ElimDead rejected lowered source fixture {i}: before={← ppCode before}; after={← ppCode after}"
  logInfo "ElimDead: 16 Lean expressions lowered by upstream toLCNF and accepted"

run_meta do
  (runFixtures *> runGraphs *> testRejects *> runLowered).run

end LeanInLean.PassTests
