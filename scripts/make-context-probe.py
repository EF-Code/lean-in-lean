"""Copy the exact pinned pure caller and instrument its dead-let call site."""
from hashlib import sha256
from pathlib import Path
import sys

source, output = map(Path, sys.argv[1:])
raw = source.read_bytes()
if sha256(raw).hexdigest() != "78d85ef350dec90a73e7393542072bc73c649cec41669acb0e29393c5d44868c":
    raise SystemExit("ExtractClosed.lean differs from the pinned source")
original = raw.decode()
start = "partial def Decl.extractClosed (decl : Decl .pure) (sccDecls : Array (Decl .pure)) :"
stop = "\ndef extractClosed : Pass where"
i, j = original.index(start), original.index(stop)
caller = original[i:j].replace(
    "Decl.extractClosed (decl : Decl .pure) (sccDecls : Array (Decl .pure)) :",
    "Decl.extractClosedContextProbe (decl : Decl .pure) (sccDecls : Array (Decl .pure))\n"
    "    (observe : Decl .pure → CompilerM Unit) :",
    1,
)
needle = "    decl ← decl.elimDeadVars"
if caller.count(needle) != 1:
    raise SystemExit("Expected one pure dead-let call in Decl.extractClosed")
caller = caller.replace(needle, "    observe decl\n    decl ← decl.elimDeadVarsCertified")
output.write_text(original[:j] + "\n" + caller + original[j:])
