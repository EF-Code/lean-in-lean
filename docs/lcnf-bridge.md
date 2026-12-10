# Validating one step of Lean's dead-code pass

The checker imports Lean 4.36.0's LCNF types. The test harness runs the
[upstream pass](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/LCNF/ElimDead.lean)
through its public entry point, `Decl.elimDeadVars`. It does not run a
port of that function.

## Accepted fragment

The input is closed, straight-line `Code .pure`: a sequence of
`Nat`-typed lets followed by a return of an earlier binder. Right-hand
sides may be Nat literals, references to earlier bindings, or exact
applications of `Nat.zero`, `Nat.succ`, and `Nat.add`. The decoder
requires the specified number and kind of arguments and no universe
arguments. It checks scoping and rejects duplicate binders. Input and
output share the input's free-variable identifiers when numbering names;
a new output binding identifier is rejected.

The checker decodes both programs and requires the decoded output to
equal the verified optimizer's output, including the retained bindings.
It intentionally rejects changes outside that exact transformation,
even if an alternative output would also be correct.

## Guarantee

`evalNative` is an evaluator expressed directly on `Code .pure` with
environments keyed by Lean's `FVarId`. It shares the syntax whitelist
with the decoder, but does not renumber identifiers, call the decoder,
or evaluate the model expressions. Types and scoping are checked by the
decoder, not by the evaluator.

- Decoder adequacy relates numbered model environments to native
  environments. A successful decode has the same value under both.
- `checkPassResult_sound` connects checker acceptance to equality of
  the decoded programs' results.
- `checkPassResult_native` composes those facts: for any environment,
  both original LCNF programs evaluate directly to `some n` for the
  **same** `n`. Equality of two failed evaluations is not enough.

This is a **per-output validation theorem** for the specified evaluation
rules. It is not a proof that Lean's pass always produces a certificate
for every supported input, a proof of the lowering step, or a
correspondence theorem for Lean's executable backend. Effects, recursion,
polymorphism, join points, closures, foreign calls, and native code
generation are out of scope.

## Reproduce

```sh
lake build
lake env lean LeanInLean/PassTests.lean
```

The second command applies upstream `Decl.elimDeadVars` to 256
constructed fixtures and 512 generated dependency graphs. It also
lowers 16 Lean expressions through upstream `toLCNF` before applying
the pass. All 784 accepted pairs are evaluated directly on their LCNF
instructions; ten negative controls test rejection. A separate pair of
concrete LCNF terms has a certificate proved by kernel reduction
(`decide +kernel`, not `native_decide`). That pair is independent of
the executed compiler fixtures.
