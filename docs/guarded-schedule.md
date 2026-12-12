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
