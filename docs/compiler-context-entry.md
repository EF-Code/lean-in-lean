# Local context at the pure ElimDead call

This audit is specific to Lean 4.36.0, pinned at
[`611c117b`](https://github.com/leanprover/lean4/commit/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9),
and its built-in pass manager. The certified dispatcher is an overlay,
not part of the stock compiler.

## Where the context comes from

- [Lowering](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Compiler/LCNF/ToDecl.lean#L50-L97)
  runs inside `CompilerM`. Helpers such as
  [`mkLetDecl`](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Compiler/LCNF/CompilerM.lean#L385-L391)
  install the same declaration they return.
- [The pass loop](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Compiler/LCNF/Main.lean#L191-L231)
  runs passes in the same compiler state. It does not reconstruct the local
  context at each iteration. Pure `saveMono` requests an unconditional
  checkpoint: the
  [pure checker](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Compiler/LCNF/Check.lean#L165-L171)
  compares the entire let declaration against the corresponding context
  lookup. This is an executable check, not a proof about every earlier pass.
- [Built-in scheduling](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Compiler/LCNF/Passes.lean#L132-L159)
  puts the standalone `elimDeadVars` in the impure phase, which takes the
  fallback. The relevant direct pure call is
  [`Decl.extractClosed`](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Compiler/LCNF/ExtractClosed.lean#L243-L261):
  it visits and rewrites the body after the `saveMono` checkpoint, then
  invokes dead-let elimination only if it produced a new closed declaration.

## What was proved and observed

`CompilerPlan.unsupported_of_nullary_global` proves that any body with a
retained zero-argument global let value other than `Nat.zero` lies outside the
certified fragment. The theorem is about the shape of the body, not a
reachability proof for every possible run of ExtractClosed.

The [test](../tests/CompilerContextEntry.lean) lowers two source declarations
and runs the real built-in pure pass prefix, checking after each pass. Each
fixture remains a singleton, and both bodies enter ExtractClosed in the
supported fragment with matching context entries. The overlay verifier then
copies the checksum-pinned `Decl.extractClosed` body, adding a read-only
observation at its pure dead-let call and using the overlay's fresh dispatcher
symbol. No compiler scheduling or production code is changed:

| Fixture | Observation |
| --- | --- |
| Nat literal `18446744073709551617` | Extraction produced a closed declaration. At the dead-let call, every let matched its native context entry, but the retained generated nullary global forced fallback. |
| Nat literal `17` | No closed declaration was generated, so the pure dead-let call was not made. |

These results do not establish that `ExtractClosed.visitDecl` preserves
`ContextRealizes` for all inputs, or that an ordinary built-in compilation
can reach the certified route after extraction. The certified branch's own
fixture tests still exercise that route directly.

Run `bash scripts/check-proof-visible.sh --certified` with the pinned toolchain
to rerun both the dispatcher fixtures and the caller probe.
