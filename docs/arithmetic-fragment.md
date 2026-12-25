# Certified arithmetic and liveness normal form

## Scope

This extension is pinned to Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9).
The existing closed, straight-line, pure Nat LCNF fragment now admits exact
zero-universe binary calls to `Nat.mul`, `Nat.sub`, `Nat.div`, and `Nat.mod`
in addition to the prior literals, aliases, zero, successor, and addition.
Both operands must be in scope. No arbitrary function, type coercion, effect,
join point, external declaration, or parameter is added.

The semantics are Lean's total natural-number functions, including truncated
subtraction, division by zero returning zero, and remainder by zero returning
the dividend. These are not machine-integer overflow semantics. The checker
retains the original native declarations; it does not introduce arithmetic
constant folding or rearrange operands.

## Kernel-checked results

- The existing model evaluation, free-variable relation, congruence, decoder
  adequacy, scope deletion, producer completeness and direct native semantic
  preservation all extend to the four operations.
- `DeadLet.elimDead_normal`: every retained let in the optimized model has
  a free use in its recursively optimized body.
- `DeadLet.elimDead_eq_self_of_normal`, `DeadLet.elimDead_idempotent`:
  a model in live normal form is unchanged by optimization; applying the
  model optimizer twice yields the same expression.
- `LCNFBridge.checkPassResult_normal_form`: accepted native pairs decode to
  an optimized model that satisfies live normal form and is a fixed point.
  This is a theorem about the decoded model, not a universal native
  idempotence theorem under fresh binder numbering.
- The existing native exact-context guard, plan production and erasure
  theorems still elaborate for the widened fragment. The overlay proofs of
  supported dispatch and context preservation remain unchanged.

`tests/ArithmeticCertificates.lean` checks concrete certificates by kernel
reduction and explicit edge results for zero divisors and truncated
subtraction. The printed axioms for the new normal-form proof are empty;
the other audited proofs use only standard Lean axioms (propext,
Classical.choice and/or Quot.sound). No sorry or native_decide is used.

## Executed controls

| Cohort | Cases | Checks |
| --- | ---: | --- |
| Existing LCNF fixtures | 256 | Accepted pairs, expected results, liveness |
| Existing dependency graphs | 512 | 6,023 bindings removed |
| Existing source lowering | 16 | Upstream toLCNF and ElimDead |
| Four new operators × eight values × eight values | 256 | Live result, dead chain, repeated pass identity |
| New lowered expressions | 32 | Source lowering and arithmetic result |
| Mixed arithmetic dependency graphs | 512 | Independent retained-binder index oracle, arithmetic values, repeated native pass identity; 5,646 removals |
| **Total positive native programs** | **1,584** | Stock and separately compiled certified overlay |

The independent graph oracle records earlier dependencies by index while
constructing the input, propagates reachability backwards from the return
index, and requires the exact ordered retained-ID list. It does not use the
decoder or the optimizer to choose that list. It is an executable control,
not a universally proved minimality theorem. Six new negative controls
reject changed operand order, changed binary operator, incorrect arity,
universe arguments, and an erased operand. The original ten checker and
six producer controls also remain in the suite.

The normal compilation driver also reaches the opt-in scheduled certified
path on a source definition using the four new arithmetic functions and
native literals. Thirteen lets become eleven; the actual post-pass native
context must agree with every surviving declaration and contain no removed
identifier. The compiled value is 1.

Both runs of the positive suite (stock and certified overlay) report the
same counts. The overlay uses the repository's existing patches against the
checksum-pinned upstream source, and explicitly calls its fresh certified
symbol. No installed compiler files are changed.

## Reproduce

```sh
lake build
lake env lean LeanInLean/PassTests.lean
lake env lean tests/ArithmeticCertificates.lean
lake env lean tests/ScheduledContext.lean
bash scripts/check-proof-visible.sh --certified
```

Toolchain archive SHA-256:
`2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`
(as reported for the official Linux v4.36.0 release asset).

## Prior art and next boundary

[Lean4Lean](https://arxiv.org/abs/2403.14064) focuses on the kernel rather
than this compiler fragment. [CompCert](https://compcert.org/doc/) and
[verified SSA liveness analysis](https://pmc.ncbi.nlm.nih.gov/articles/PMC7324086/)
establish that verified liveness and dead-code elimination are not new
concepts. The contribution here concerns a concrete native Lean compiler
fragment and its guard, not a general novelty claim.

[Interactive Translation Validation](https://arxiv.org/abs/2612.31446)
motivates separating proof obligations and retaining certification under
real compiler passes. This result does not verify Lean's full compiler,
lowering, backend, or semantics of all upstream code. The next important
boundary is parameterized pure functions with open environments, requiring
verified initial scope and parameter type/context handling rather than
loosening the guard.
