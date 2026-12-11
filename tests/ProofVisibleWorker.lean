import Lean.Compiler.LCNF.ElimDead
import Lean.Compiler.LCNF.PrettyPrinter

open Lean Lean.Compiler.LCNF

-- These equations are used *from outside* the patched module.
example (id : FVarId) :
    (Code.return id : Code .pure).elimDeadVisible =
      (do modify (fun uses => uses.insert id); pure (.return id)) := by
  rw [Code.elimDeadVisible_return]

example (decl : Decl .pure) :
    decl.elimDeadVars = (do
      let value ← decl.value.mapCodeM fun code => code.elimDeadVisible.run' {}
      pure { decl with value }) :=
  Decl.elimDeadVars_eq_visible decl

example (decl : LetDecl .pure) (k : Code .pure) :
    (Code.let decl k).elimDeadVisible =
      (do
        let k' ← k.elimDeadVisible
        if (← get).contains decl.fvarId then
          modify (fun uses => elimDeadLetUses uses decl.value)
          pure (.let decl k')
        else
          eraseLetDecl decl
          pure k') := by
  rw [Code.elimDeadVisible_let_pure]

private def checkResult {pu : Purity} (label : String) (input expected : Code pu) :
    CompilerM Unit := do
  let actual ← input.elimDeadVisible.run' {}
  unless actual == expected do
    throwError "{label}: unexpected output: {← ppCode actual}"

private def checkCases : CompilerM Unit := do
  let ty := mkConst ``Nat
  let discr ← mkLetDecl (pu := .pure) `d ty (.lit (.nat 0))
  let spareA ← mkLetDecl (pu := .pure) `unusedA ty (.lit (.nat 1))
  let spareB ← mkLetDecl (pu := .pure) `unusedB ty (.lit (.nat 2))
  let ret : Code .pure := .return discr.fvarId
  let input := Code.let discr (.cases (.mk ``Nat ty discr.fvarId #[
    .alt ``Nat.zero #[] (.let spareA ret), .default (.let spareB ret)]))
  let expected := Code.let discr (.cases (.mk ``Nat ty discr.fvarId #[
    .alt ``Nat.zero #[] ret, .default ret]))
  checkResult "case alternatives" input expected

private def checkFun : CompilerM Unit := do
  let ty := mkConst ``Nat
  let x ← mkLetDecl (pu := .pure) `x ty (.lit (.nat 4))
  let spare ← mkLetDecl (pu := .pure) `unused ty (.lit (.nat 5))
  let ret : Code .pure := .return x.fvarId
  let f ← mkFunDecl (pu := .pure) `f ty #[] (.let spare ret)
  let call ← mkLetDecl (pu := .pure) `result ty (.fvar f.fvarId #[])
  let k : Code .pure := .let call (.return call.fvarId)
  let newF : FunDecl .pure := .mk f.fvarId f.binderName f.params f.type ret
  checkResult "live local function" (.let x (.fun f k)) (.let x (.fun newF k))

private def checkJoin : CompilerM Unit := do
  let ty := mkConst ``Nat
  let x ← mkLetDecl (pu := .pure) `x ty (.lit (.nat 7))
  let unused ← mkLetDecl (pu := .pure) `unused ty (.lit (.nat 11))
  let ret : Code .pure := .return x.fvarId
  let jp ← mkFunDecl (pu := .pure) `join ty #[] (.let unused ret)
  let newJP : FunDecl .pure := .mk jp.fvarId jp.binderName jp.params jp.type ret
  let jump : Code .pure := .jmp jp.fvarId #[]
  checkResult "live join point" (.let x (.jp jp jump)) (.let x (.jp newJP jump))

private def checkImpure : CompilerM Unit := do
  let ty := mkConst ``Nat
  let x ← mkLetDecl (pu := .impure) `x ty (.lit (.nat 2))
  let action ← mkLetDecl (pu := .impure) `keptCall ty (.fap `fixtureCall #[.fvar x.fvarId])
  let dead ← mkLetDecl (pu := .impure) `dead ty (.lit (.nat 3))
  let ret : Code .impure := .return x.fvarId
  checkResult "impure non-nullary application"
    (.let x (.let action (.let dead ret))) (.let x (.let action ret))

run_meta do
  (checkCases *> checkFun *> checkJoin *> checkImpure).run
  logInfo "Proof-visible ElimDead: case, local-function, join-point, and impure-let checks passed"

#print axioms Lean.Compiler.LCNF.Code.elimDeadVisible_let_pure
#print axioms Lean.Compiler.LCNF.Decl.elimDeadVars_eq_visible
