# Lean in Lean

Formal verification of Lean 4 compiler passes.

This project starts with dead-code elimination in Lean Compiler Normal Form
(LCNF). It complements [Lean4Lean](https://arxiv.org/abs/2403.14064),
which studies the proof-checking kernel.

## Current results

- [Dead-let soundness](LeanInLean/DeadLet.lean): removing unused let
  bindings preserves evaluation in a small, total language with lexical
  shadowing.
- [LCNF output checker](LeanInLean/LCNFBridge.lean): if the checker accepts
  a before/after pair from the supported Nat fragment, its decoded
  programs have identical results. The test suite uses Lean's real pass
  at v4.36.0, rather than a reimplementation.

See [the bridge notes](docs/lcnf-bridge.md) for the accepted syntax,
guarantee, and remaining trust boundary. The project does not yet verify
that the production pass is correct for all inputs.

## Build and test

With the toolchain pinned in `lean-toolchain`:

```sh
lake build
lake env lean LeanInLean/PassTests.lean
```
