# Certified parameterized arithmetic bodies

Base: certified-arithmetic 497a166af249bd740c3d7903fad2dd46fbfc324c; Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9).

## Result

The open producer accepts straight-line pure Nat bodies with a fixed array of Nat parameters. Parameters and local binders share one unique identifier numbering; the initial scope is exactly the parameters. Parameter/let collisions, missing references, forward references, duplicate parameter identifiers and non-Nat parameters fail closed. The same parameter array is passed to both sides of the translation validator.

- `checkOpenResult_sound`: model semantics, live normal form and model idempotence.
- `checkOpenResult_native`: for every native environment, an accepted pair has a defined, identical Nat result.
- `produceOpen_domain`, `produceOpen_preserves`: total producer on exactly the admitted fragment; one output works for every native environment.
- `buildOpen_structure`, `buildOpen_context_realizes`: original return identifier, exact retained-declaration sublist and context lookup.
- `guardedOpenPlan_domain`: admission iff the body is supported and all parameter and let records match the input context exactly.
- `runOpenWithContext_admitted`: preservation for all environments, exact parameter and surviving let records after state transformation; the executable branch updates only the body and pure let table.

The new opt-in installer `installOpenAfterInit` is separate from the closed dispatcher. No stock pass schedule or patched upstream dispatcher is changed.

## Verification

Run `lake build` then `bash scripts/check-proof-visible.sh --certified` on the pinned release. The accompanying validation log is the captured output (temporary path normalized).

- 512 parameterized graphs, 1–4 parameters, eight assignments each (4,096 assignments); producer output exactly matched the stock dead-let result and independent dependency-index oracle. The independent arithmetic evaluator agreed, including zero divisors and large integers. 5,337 lets removed. A repeated native pass produced identical code in all 512 cases.
- Two ordinary source functions were compiled through the new registered pass immediately after init; one arithmetic function retained 5 of 7 lets, one returned a parameter directly and removed all 2 lets. Both matched independent expected arithmetic over 81 pairs, including 127-bit values.
- Kernel reduction checks reject duplicate/non-Nat/missing parameters, identifier collision, forward reference, wrong operand order and stale parameter metadata. Actual missing context rejected without changing code or signature.
- Prior 1,584 closed-program regression suite passed on stock and separate patched overlay. All inspected proof axioms are the standard Lean axioms; no sorry or native_decide used.

## Scope and prior work

This is translation validation for a restricted native representation and a proof of its selected Nat operational semantics, not verification of arbitrary Lean compilation, lowering, code generation, recursion, closures, dependent types, branches, effects, or whole-program behavior. The context theorem concerns exact records, not every possible invariant of arbitrary malformed compiler contexts. Upstream output agreement is tested, not a universal theorem about the opaque upstream implementation. The proof itself is not a claim of novelty in compiler theory.

The design follows the verified-pass/translation-validation distinction exemplified by [CompCert](https://compcert.org/doc/) and is complementary to the verified checker work in [Lean4Lean](https://arxiv.org/abs/2403.14064). The compiler interfaces are taken from [LCNF at the pinned Lean release](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Compiler/LCNF). The next serious expansion is control flow (branch-dependent liveness and join-point scoping), with separate formal semantics and a conservative admission gate.
