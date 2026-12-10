# Validating one step of Lean's dead-code pass

This checker imports the real Lean 4.36.0 LCNF types and runs the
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

`LeanInLean.LCNFBridge.checkPassResult_sound` proves that an accepted
pair decodes to two programs with the same result under every
environment in the project's Nat semantics. This is a **per-output
validation theorem**. It is not a proof that Lean's implementation passes
the validator for every eligible input, a proof of the lowering step, or
a machine-checked correspondence with the runtime semantics of full LCNF.
The interpretation of the admitted Nat primitives is explicit in the
decoder. Effects, recursion, polymorphism, join points, closures,
foreign calls, and native code generation are out of scope.

## Reproduce

```sh
lake build
lake env lean LeanInLean/PassTests.lean
```

The second command applies upstream `Decl.elimDeadVars` to 256
constructed fixtures and 512 generated dependency graphs. It also
lowers 16 Lean expressions through upstream `toLCNF` before applying
the pass. Ten negative controls test rejection of malformed,
unsupported, or modified output. The fixtures are deterministic and
are not a claim about coverage across Lean projects.
