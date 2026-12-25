# Lean in Lean

Formal verification of Lean 4 compiler passes.

This project starts with dead-code elimination in Lean Compiler Normal Form
(LCNF). It complements [Lean4Lean](https://arxiv.org/abs/2403.14064),
which studies the proof-checking kernel.

## Current results

- [Certified arithmetic fragment](docs/arithmetic-fragment.md): extends the
  checker and total producer to multiplication, truncated subtraction,
  division, and modulo, including zero divisors. The decoded output is
  proved to be dead-let normal and model optimization is idempotent.
  The stock and certified overlay pass agree on 1,584 native fixtures.

- [Dead-let soundness](LeanInLean/DeadLet.lean): removing unused let
  bindings preserves evaluation in a small, total language with lexical
  shadowing.
- [LCNF output checker](LeanInLean/LCNFBridge.lean): for supported
  before/after pairs that pass validation, direct evaluation of the two
  native LCNF programs returns the same natural number. Tests exercise
  Lean's real dead-code elimination pass at v4.36.0.

- [Certified producer](LeanInLean/LCNFBridge.lean): for every supported
  native input, the total optimizer produces an output that the checker
  accepts. It is an alternative implementation, not a proof about
  Lean’s shipped pass.

- [Proof-visible upstream patch](docs/proof-visible-worker.md): refactors
  Lean 4.36's own dead-code worker into a total definition and exposes
  equations for its compiler entry point. The patch is not merged upstream.

- [Certified compiler dispatch](docs/certified-dispatch.md): an opt-in
  overlay patch routes the supported fragment through the proved producer
  and proves acceptance and the exact native local-context lookup
  changes at the patched declaration entry point, including preservation
  of retained declarations and resolution of the original return operand.

- [Opt-in guarded schedule](docs/guarded-schedule.md): an early pure pass
  checks exact native context entries before optimizing and has an
  ordinary source compilation witness.

See [the bridge notes](docs/lcnf-bridge.md) for the accepted syntax,
guarantee, and remaining trust boundary. The project does not yet verify
that the production pass is correct for all inputs.

## Build and test

With the toolchain pinned in `lean-toolchain`:

```sh
lake build
lake env lean LeanInLean/PassTests.lean
# Optional: exercise the certified compiler overlay.
bash scripts/check-proof-visible.sh --certified
```

### Parameterized certified fragment (research)

An independent opt-in early pure pass now supports straight-line functions with
Nat parameters, proving semantic preservation for every assignment and checking
exact parameter and let records. See [parameterized fragment](docs/parameterized-fragment.md)
and the [validation log](docs/parameterized-validation.log).
