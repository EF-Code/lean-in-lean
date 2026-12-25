# Opt-in guarded scheduling

The [pinned context-entry audit](compiler-context-entry.md) did not observe
the certified branch under the built-in schedule. The standalone pass is
impure; the pure ExtractClosed fixture called dead-let elimination only after
inserting a generated global that the certified subset rejects. These
observations do not prove universal unreachability.

The experimental [scheduled pass](../LeanInLean/ScheduledElimDead.lean) is a
separate opt-in route after pure `init`, before the later base passes. It
reads the existing local context; it neither rebuilds nor repairs it.
Importing the library alone does not install the pass. To opt in to the
experimental schedule in a Lean source module:

```lean
import Lean.Compiler.LCNF.Passes
import LeanInLean.ScheduledElimDead

@[cpass] meta def installCertifiedNat :
    Lean.Compiler.LCNF.PassInstaller :=
  LeanInLean.ScheduledElimDead.installAfterInit
```

## What the guard proves

The [guard](../LeanInLean/ContextGuard.lean) compares exact round-trippable
representations of supported Nat let declarations. It checks identifier,
binder name, actual Nat type and exact right-hand-side syntax. For example,
a literal zero is not interchangeable with a reference to `Nat.zero`.
It does not rely on Lean's general expression Boolean equality.

- `guardedPlan_domain`: a plan exists **if and only if** the body is
  supported and the incoming context contains every exact let declaration.
  This quantifies over all bodies and contexts, not a sample.
- `runWithContext_admitted`: the actual pass action applies that plan,
  and the resulting context contains each surviving exact declaration.
- `runWithContext_rejected`: rejected bodies are returned unchanged, with
  no context edits. The rest of Lean's compiler still runs normally.

These results do not prove that all upstream passes supply correct contexts,
or that the unsupported compiler fragment is correct. They verify the guard
and the selected branch of the opt-in schedule.

## Ordinary compilation witness

The scheduled test registers an observed version of the pass using the
same `cpass` mechanism. Lean's normal compiler driver compiles a source
`def` whose built-in `nat_lit` terms lower directly to the permitted Nat
literal syntax. At the scheduled boundary the guard admits the declaration,
and the pass reduces five lets to three. Compiler evaluation returns 42.
A source control using ordinary numeral notation lowers through `OfNat`
at this early checkpoint; it is rejected without edits and also evaluates
to 42. Additional tests reject missing and structurally wrong context entries.

With the pinned toolchain, run `lake build` followed by
`lake env lean tests/ScheduledContext.lean`. The full certified overlay test
also runs this regression.

## After the first base simplifier

Clients can instead use
`LeanInLean.ScheduledElimDead.installAfterFirstSimp`. This inserts the same
guarded pass immediately after base `simp`, occurrence 0, before closed-term
extraction. It does not change the whitelist, handle `OfNat` directly, or
alter the order of any built-in stages.

The [post-simplifier test](../tests/PostSimpNumeral.lean) observes normal
source compilation at `init`, `pullInstances`, and the first `cse`. All
three reject the ordinary numeral fixture with its nine lets, including
instance and projection operations. The first `simp` does the work of
lowering it to a native literal and removing unused bindings. The certified
pass admits that one-let body with an **identity plan**, and evaluation
returns 42. This is a reachability result, not an additional optimization
on that fixture.

A negative control against treating surface numeral syntax as its printed
value installs a local `OfNat Nat 41` instance returning 73. Lean's own
simplifier supplies the native value 74 for `Nat.succ 41`; the guarded pass
preserves it, and evaluation returns 74. We neither rewrite user-defined
instances nor assume numerals have a particular denotation.

`CompilerPlan.build_literal_normal_form` proves for every binder identifier,
name and natural number that a body consisting of one Nat literal binding
and its return yields an identity plan with no erasures.
`ContextGuard.guarded_literal_normal_form` proves that the guard selects
this plan exactly when that declaration is present verbatim in the context.
Neither theorem verifies the simplifier or proves that it normalizes every
ordinary numeral expression. Run `lake env lean tests/PostSimpNumeral.lean`
after `lake build`, or use the full certified overlay check.

## Native registration invariant and constructor-only witness

[ContextRegistration](../LeanInLean/ContextRegistration.lean) proves the
lookup effect of Lean's actual `LCtx.addLetDecl`, the write used by
`CompilerM.mkLetDecl`. A fresh write supplies the exact new binding and
preserves the continuation's context. For every supported body, its binder
identifiers are distinct; registering the body's exact declarations using
those native writes therefore admits it, regardless of the prior context.
This verifies a sufficient registration trace, not that every earlier
compiler pass produces that trace or preserves the invariant.

The [scheduled test](../tests/ScheduledContext.lean) now checks the public
installer's placement and adds a source definition using only `Nat.zero`
and `Nat.succ`, with no `nat_lit`, source numerals or injected LCNF. The
ordinary driver reaches the certified pass immediately after `init` and
reduces six lets to four. It checks that erased identifiers are absent
from the actual compiler context and that surviving declarations still
match exactly. The compiled definition evaluates to 2. This demonstrates
nontrivial elimination in the opt-in schedule, not an improvement to the
final code produced by stock Lean. Ordinary numeral notation still reaches
the later checkpoint with an identity plan in the existing regression.

## Arithmetic source witness

The early scheduled pass additionally admits a source expression composed of
`Nat.mul`, `Nat.sub`, `Nat.div` and `Nat.mod` on native literals,
reduces 13 lets to 11, preserves the exact retained context entries, and
leaves the compiled result equal to 1. See the
[arithmetic fragment audit](arithmetic-fragment.md) for its scope.
