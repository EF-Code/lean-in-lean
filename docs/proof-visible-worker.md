# A proof-visible refactor of upstream ElimDead

This is a [source patch](../patches/lean-v4.36-proof-visible-elim-dead.patch)
against Lean 4.36.0, commit
[`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`](https://github.com/leanprover/lean4/commit/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9).
It modifies the actual worker in `Lean.Compiler.LCNF.ElimDead`, not
the independent optimizer in this repository. It has not been submitted
or merged upstream.

## What changed

- The original mutually recursive `partial` worker becomes a total
  definition. Its termination proof uses `sizeOf` on native LCNF code.
  For case alternatives, membership in the original array supplies the
  size bound needed for the recursive call.
- The traversal still uses the existing compiler state, liveness
  collection and impure-elimination guard. For retained lets it now
  constructs the continuation directly, so the proof does not have to
  reduce the opaque pointer-reusing update helper.
- `Decl.elimDeadVars_eq_visible` proves that the patched dispatcher
  calls the proof-visible worker. Imported theorems expose the
  `return` and pure `let` equations. The corresponding test module
  uses those equations from outside the patched source file.

The patch does not prove equivalence to the old opaque implementation.
The array traversal and retained-let construction may change allocation
behavior. Full compiler bootstrapping and performance measurement are
not part of this result.

## Reproduce on GNU/Linux

With the repository's pinned Lean toolchain, Python 3 and GNU `patch`:

```sh
bash scripts/check-proof-visible.sh
```

The script verifies the installed upstream source checksum, compiles the
actual patched module in a disposable overlay, then imports its equations.
It runs the existing 784 positive fixtures under the stock compiler and
against the patched worker directly. Their logs must match. The direct
driver uses a symbol absent from stock Lean, so it does not simply call
the old precompiled dispatcher. Four additional synthetic LCNF checks
exercise case alternatives, local functions, join points and impure lets.

The general worker's universal acceptance remains unproved.
A [second patch](certified-dispatch.md) instead routes the supported Nat
fragment to the certified producer and proves acceptance at the
patched compiler entry point.
