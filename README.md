# Lean in Lean

Formal verification of Lean 4 compiler passes.

The first milestone is dead-code elimination in Lean Compiler Normal Form
(LCNF). This project complements [Lean4Lean](https://arxiv.org/abs/2403.14064),
which studies the proof-checking kernel, rather than duplicating it.

## What is proved now

`LeanInLean.DeadLet.elimDead_correct` proves that removing unused let bindings
preserves evaluation in an executable model with natural-number arithmetic,
total evaluation, and lexical shadowing. The model is deliberately small:
it is not Lean's LCNF and the theorem does not verify Lean's compiler.

## Next milestone

Pin the [upstream LCNF pass](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/LCNF/ElimDead.lean),
state a semantics for a precisely bounded LCNF fragment, and relate the
model to that fragment and the pass's actual implementation. Keep effects,
divergence, foreign calls, and low-level resource behavior outside the
first theorem's scope. A proof about a separate model is not a proof about
the production implementation.

## Build

Install the Lean toolchain selected by `lean-toolchain`, then run:

```sh
lake build
```
