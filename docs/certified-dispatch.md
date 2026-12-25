# A certified route through the patched compiler

The [second patch](../patches/lean-v4.36-certified-elim-dead-dispatch.patch)
layers on top of the [proof-visible worker patch](proof-visible-worker.md)
for Lean 4.36.0. It changes `Decl.elimDeadVars`, the production pass's
declaration entry point, in the local overlay. It has not been submitted
to Lean or shipped in a compiler release.

## How it works

For supported pure LCNF code, the entry point invokes the
[certified plan builder](../LeanInLean/CompilerPlan.lean). The builder
runs the previously proved total producer, records the original let
declarations absent from its output, and orders their erasures
continuation-first. The compiler applies those edits to its local
context with one `modifyLCtx` action and returns the planned native code.
The action folds Lean's native `LCtx.eraseLetDecl` in the plan's order. It does not run the
checker to decide whether to keep the result, so checker acceptance is
a theorem, not a runtime filter. Unsupported, impure, and external
declarations use the general worker.

## What is proved

- `CompilerPlan.build_domain`: a plan exists exactly on the original
  checker input fragment.
- `CompilerPlan.erase_spec`: a declaration is on the erase list exactly
  if it was in the input and its identifier does not occur among
  output bindings. The list is built in reverse input order.
- `Decl.elimDeadVars_accepts_supported`: for **every** supported input
  body, a plan exists, its output passes the checker, and the patched
  compiler action equals the plan's context erasures followed by return
  of the declaration containing that exact output.
- `Decl.elimDeadVars_preserves_supported`: direct evaluation of the
  input and that output returns the same defined Nat under the specified
  fragment semantics.

- `Decl.elimDeadVars_context_supported`: for any incoming native local
  context and identifier, the exact context transformer used by the
  patched action returns `none` for pure-let lookups of input-only
  identifiers; every other pure-let lookup is unchanged.
- `CompilerPlan.eraseContext_other_tables`: the same fold leaves pure
  and impure parameter and function tables, and the impure let table,
  unchanged.

- `Decl.elimDeadVars_coherent_supported`: optimized bindings are an
  ordered subsequence of the original full native declarations. The
  terminal identifier is unchanged and still bound. If the before-context
  had the exact declaration at each input binding, the after-context has
  the exact declaration at every surviving binding, including the returned
  one. This is a precondition on the incoming context, not a claim that
  previous compiler passes always establish it.

The patch also proves that unsupported pure bodies and impure declarations
take the original fallback action.

This proves the **certified branch of the second patch**. It does not
prove equivalence to the stock pass or to the first patch's general
traversal. The theorem characterizes the finite compiler action; it
does not verify the full compiler's state machinery, lowering, or
native code generation.

See the [context-entry audit](compiler-context-entry.md) for the actual pure
caller, its preceding compiler checkpoint, and the probe that observes
fallback after a retained extracted global.

## Reproduce

Using the pinned toolchain on GNU/Linux, run:

```sh
bash scripts/check-proof-visible.sh --certified
```

The script builds the proof library, applies both patches to a
disposable overlay, and runs 1,584 inputs through the actual certified
branch using its fresh compiled symbol. Each input must select the
proved route, the returned code must equal the plan, and the existing
checker and semantics tests must pass. The imported proofs and a direct
context/fallback regression run separately. The installed toolchain is
not modified. The second patch imports this repository's proof library;
it is not a standalone upstream submission.
