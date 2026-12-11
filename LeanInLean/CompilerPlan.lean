module

public import LeanInLean.LCNFBridge

@[expose] public section

/-! A pure plan for running the proved fragment optimizer inside CompilerM. -/

namespace LeanInLean.CompilerPlan

open Lean Lean.Compiler.LCNF LeanInLean.LCNFBridge

structure Plan where
  output : Code .pure
  erase : List (LetDecl .pure)

/-- Let declarations in source order on a straight-line body. -/
def bindings : Code .pure → List (LetDecl .pure)
  | .let decl k => decl :: bindings k
  | _ => []

def planFor (input output : Code .pure) : Plan :=
  let kept := (bindings output).map (·.fvarId)
  { output, erase := (bindings input).reverse.filter (fun decl => !kept.contains decl.fvarId) }

/-- The output comes from the total producer. Context edits are computed
separately, in continuation-first order, as in the original pass. -/
def build (input : Code .pure) : Option Plan :=
  (produceAccepted input).map (planFor input)

theorem build_supported (input : Code .pure) (supported : Supported input) :
    ∃ plan, build input = some plan ∧ checkPassResult input plan.output = true := by
  obtain ⟨out, produced, accepted⟩ := produceAccepted_complete input supported
  refine ⟨planFor input out, ?_, accepted⟩
  simp [build, produced]

theorem build_domain (input : Code .pure) :
    (build input).isSome = true ↔ Supported input := by
  rw [← produceAccepted_domain]
  cases h : produceAccepted input <;> simp [build, h]

/-- Bookkeeping does not delete declarations outside the input or keep a
deleted identifier in the output. The order is the reverse input order. -/
theorem erase_spec (input : Code .pure) (plan : Plan) (d : LetDecl .pure)
    (planned : build input = some plan) :
    d ∈ plan.erase ↔ d ∈ bindings input ∧
      ((bindings plan.output).map (·.fvarId)).contains d.fvarId = false := by
  cases produced : produceAccepted input with
  | none => simp [build, produced] at planned
  | some out =>
    simp [build, produced] at planned
    subst plan
    simp [planFor, List.mem_filter]

theorem build_sound (input : Code .pure) (plan : Plan) (env : NativeEnv)
    (planned : build input = some plan) :
    checkPassResult input plan.output = true ∧
      ∃ n, evalNative env input = some n ∧ evalNative env plan.output = some n := by
  have dom : (build input).isSome = true := by simp [planned]
  obtain ⟨p, hp, accepted⟩ := build_supported input ((build_domain input).mp dom)
  have same : p = plan := Option.some.inj (hp.symm.trans planned)
  subst p
  exact ⟨accepted, checkPassResult_native input plan.output env accepted⟩

end LeanInLean.CompilerPlan
