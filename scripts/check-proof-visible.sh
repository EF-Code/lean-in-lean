#!/usr/bin/env bash
# Compile the actual patched upstream module; leave the installed toolchain untouched.
set -euo pipefail
repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
cd "$repo"
mode="${1:---worker}"
if [[ $# -gt 1 || ( "$mode" != "--worker" && "$mode" != "--certified" ) ]]; then
  echo "Usage: $0 [--worker|--certified]" >&2
  exit 2
fi
pinned=611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
if [[ $(lean --githash) != "$pinned" ]]; then
  echo "This overlay requires the repository's pinned Lean 4.36.0 toolchain." >&2
  exit 1
fi
prefix=$(lean --print-prefix)
module=Lean/Compiler/LCNF/ElimDead
work=$(mktemp -d "${TMPDIR:-/tmp}/lean-elim-visible.XXXXXX")
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work/src/Lean/Compiler/LCNF" "$work/lib"
install -m 0644 "$prefix/src/lean/$module.lean" "$work/src/$module.lean"
printf '%s  %s\n' c5a22e15eab79ebd6ef1e8f302095c69aeaccb12275f7468b505b03cde97a582 \
  "$work/src/$module.lean" | sha256sum -c -
patch --batch -p1 -d "$work" < patches/lean-v4.36-proof-visible-elim-dead.patch
if [[ "$mode" == "--certified" ]]; then
  patch --batch -p1 -d "$work" < patches/lean-v4.36-certified-elim-dead-dispatch.patch
fi
lake build

# Lean searches for a top-level package directory as a unit. Mirror its
# original files with symlinks, then replace only this module's artifacts.
cp -as "$prefix/lib/lean/Lean" "$work/lib/"
for suffix in .olean .olean.private .olean.server .ilean .ir .ir.sig; do
  rm -f -- "$work/lib/$module$suffix"
done
lake env lean --root="$work/src" -o "$work/lib/$module.olean" "$work/src/$module.lean"

lake env lean LeanInLean/PassTests.lean | tee "$work/stock.log"
lake env lean tests/ArithmeticCertificates.lean
lake env lean tests/OpenCertificates.lean
lake env lean tests/OpenGraphTests.lean

# Unlike the dispatcher, this public wrapper has no symbol in the stock
# toolchain. Calling it ensures the tests execute the patched worker.
python3 - "$work/direct-pass-tests.lean" "$mode" <<'PY'
from pathlib import Path
import sys

source = Path("LeanInLean/PassTests.lean").read_text()
start = "private def applyUpstream (input : Code .pure) : CompilerM (Code .pure) := do"
end = "\nprivate def countLets"
assert source.count(start) == source.count(end) == 1
i = source.index(start) + len(start)
j = source.index(end, i)
worker = "\n  input.elimDeadVisible.run' {}\n"
if sys.argv[2] == "--certified":
    worker = """
  let some plan := LeanInLean.CompilerPlan.build input
    | throwError "fixture did not select the certified branch"
  let decl : Decl .pure := {
    name := `fixture
    levelParams := []
    type := mkConst ``Nat
    params := #[]
    value := .code input
    inlineAttr? := none
  }
  let result ← decl.elimDeadVarsCertified
  let .code output := result.value | throwError "certified dispatch returned no code"
  unless output == plan.output do
    throwError "certified dispatch output differs from its proved plan"
  return output
"""
Path(sys.argv[1]).write_text(source[:i] + worker + source[j:])
PY

export LCNF_OVERLAY="$work/lib"
lake env bash -c 'LEAN_PATH="$LCNF_OVERLAY:${LEAN_PATH:-}" lean "$1"' _ \
  "$work/direct-pass-tests.lean" | tee "$work/patched.log"
diff -u "$work/stock.log" "$work/patched.log"
if [[ "$mode" == "--certified" ]]; then
  lake env bash -c 'LEAN_PATH="$LCNF_OVERLAY:${LEAN_PATH:-}" lean tests/CertifiedDispatch.lean'
  # Reuse the pinned caller body in a disposable overlay; leave scheduling unchanged.
  caller=Lean/Compiler/LCNF/ExtractClosed
  python3 scripts/make-context-probe.py "$prefix/src/lean/$caller.lean" "$work/src/$caller.lean"
  for suffix in .olean .olean.private .olean.server .ilean .ir .ir.sig; do
    rm -f -- "$work/lib/$caller$suffix"
  done
  lake env bash -c 'LEAN_PATH="$LCNF_OVERLAY:${LEAN_PATH:-}" lean --root="$1" -o "$2" "$3"' _ \
    "$work/src" "$work/lib/$caller.olean" "$work/src/$caller.lean"
  lake env bash -c 'LEAN_PATH="$LCNF_OVERLAY:${LEAN_PATH:-}" lean tests/CompilerContextEntry.lean'
  # Use the ordinary compiler with an explicit test-only cpass registration.
  lake env lean tests/ScheduledContext.lean
  lake env lean tests/PostSimpNumeral.lean
else
  lake env bash -c 'LEAN_PATH="$LCNF_OVERLAY:${LEAN_PATH:-}" lean tests/ProofVisibleWorker.lean'
fi
