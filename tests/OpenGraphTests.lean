import LeanInLean
import Lean.Compiler.LCNF.ElimDead
import Lean.Compiler.LCNF.CompilerM

open Lean Lean.Compiler.LCNF LeanInLean.LCNFBridge LeanInLean.CompilerPlan
open LeanInLean.ContextGuard LeanInLean.ScheduledElimDead

private def next (s : Nat) := (1664525*s+1013904223)%4294967296
private def ops : Array (Name × (Nat → Nat → Nat)) :=
  #[(``Nat.add, Nat.add),(``Nat.mul, Nat.mul),(``Nat.sub, Nat.sub),(``Nat.div, Nat.div),(``Nat.mod, Nat.mod)]
private def runGraphs : CompilerM Unit := do
  let mut removed := 0
  let mut comparisons := 0
  for seed in List.range 512 do
    let arity := 1 + seed % 4
    let mut ps : Array (Param .pure) := #[]
    for _ in List.range arity do
      ps := ps.push (← mkParam `p (mkConst ``Nat) false)
    let mut ids := ps.map (·.fvarId)
    let mut ds : Array (LetDecl .pure) := #[]
    let mut edges : Array (List Nat) := Array.replicate arity []
    let mut instructions : Array (Nat × Nat × Nat) := #[]
    let mut state := seed+1
    for _ in List.range (6 + seed%16) do
      state := next state
      let x := state%ids.size
      state := next state
      let y := state%ids.size
      state := next state
      let op := (state/16)%ops.size
      let (fn, _) := ops[op]!
      let d ← mkLetDecl `x (mkConst ``Nat) (.const fn [] #[.fvar ids[x]!, .fvar ids[y]!])
      ds := ds.push d
      ids := ids.push d.fvarId
      edges := edges.push [x,y]
      instructions := instructions.push (op,x,y)
    let target := next state%ids.size
    let input : Code .pure := ds.foldr (fun d k => .let d k) (.return ids[target]!)
    let before : CompilerM.State ← get
    let some plan := guardedOpenPlan before.lctx ps input | throwError "missing open graph plan"
    let mut needed := [target]
    for i in (List.range ids.size).reverse do
      if needed.contains i then
        for dep in edges[i]! do
          if !needed.contains dep then needed := dep :: needed
    let expected := ((List.range ds.size).filter fun i => needed.contains (i+arity)).map fun i => ds[i]!.fvarId
    unless binderIds plan.output == some expected && checkOpenResult ps input plan.output do
      throwError "open dependency oracle disagreement"
    let some again := produceOpen ps plan.output | throwError "second pass rejected"
    unless again == plan.output do throwError "native fixed point disagreement"
    let decl : Decl .pure := {
      name := `graph, levelParams := [], params := ps,
      type := mkConst ``Nat, value := .code input, inlineAttr? := none }
    let result ← runOpen decl
    let .code out := result.value | throwError "missing open code"
    let after : CompilerM.State ← get
    unless out == plan.output && checkParams after.lctx ps && checkContext after.lctx out do
      throwError "wrong open dispatch or context"
    for d in plan.erase do
      unless (after.lctx.letDeclsPure[d.fvarId]?).isNone do throwError "erased binding survived"
    modifyLCtx fun _ => before.lctx
    let old ← decl.elimDeadVars
    let .code upstream := old.value | throwError "upstream missing code"
    unless upstream == out do throwError "upstream and certified output differ"
    for trial in List.range 8 do
      let vals := (List.range arity).toArray.map fun j =>
        if trial == 0 then 0 else if trial == 7 then 2^64 + j else (seed + trial * (j+3)) % 17
      let mut evaluated := vals
      for (op,x,y) in instructions do
        evaluated := evaluated.push (ops[op]!.2 evaluated[x]! evaluated[y]!)
      let env : NativeEnv := fun id =>
        match (ps.toList.findIdx? (fun p => p.fvarId == id)) with
        | some i => vals[i]!
        | none => 999999
      unless evalNative env input == some evaluated[target]! && evalNative env out == some evaluated[target]! do
        throwError "independent arithmetic oracle disagreement"
      comparisons := comparisons + 1
    removed := removed + ds.size - expected.length
    -- No cross-fixture context accumulation.
    modifyLCtx fun _ => {}
  logInfo m!"512 parameterized native graphs, {comparisons} parameter assignments, exact stock output and independent liveness oracle; {removed} lets removed"

private def runNegativeContexts : CompilerM Unit := do
  let p : Param .pure ← mkParam `p (mkConst ``Nat) false
  let input : Code .pure := .return p.fvarId
  let s : CompilerM.State ← get
  unless (guardedOpenPlan s.lctx #[p] input).isSome do throwError "valid context rejected"
  let changed := { p with binderName := `other }
  unless (guardedOpenPlan s.lctx #[changed] input).isNone do throwError "wrong binder accepted"
  modifyLCtx fun ctx => ctx.eraseParam p
  let missing : CompilerM.State ← get
  unless (guardedOpenPlan missing.lctx #[p] input).isNone do throwError "missing param accepted"
  let decl : Decl .pure := {
    name := `bad, levelParams := [], params := #[p],
    type := mkConst ``Nat, value := .code input, inlineAttr? := none }
  let out ← runOpen decl
  let .code code := out.value | throwError "missing rejected code"
  let after : CompilerM.State ← get
  unless code == input && out.params == decl.params && (after.lctx.paramsPure[p.fvarId]?).isNone do
    throwError "rejection changed the signature, code, or context"
  logInfo "Missing and stale parameter contexts rejected; failed dispatch unchanged"
run_meta do
  (runGraphs *> runNegativeContexts).run
