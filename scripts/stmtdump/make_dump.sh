#!/usr/bin/env bash
# Dump the elaborated statements of every theorem in optimality/Audit.lean and of the eight
# compared theorems (Solution.lean), with a hash of each type and of every project constant
# (type, and body for definitions) the type depends on.  Brief 50.
#   usage: scripts/stmtdump/make_dump.sh <checkout> <out-prefix> [extra names...]
# <checkout> must already be built (root: `lake build Solution`; optimality: `lake build Optimality Density`).
# Writes <out-prefix>-opt.txt and <out-prefix>-root.txt. Compare two dumps with compare.py.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
co="$(cd "$1" && pwd)"; out="$2"; shift 2
names="$(grep -h '^#print axioms' "$co/optimality/Audit.lean" | awk '{print $3}' | tr '\n' ' ') $*"
{ echo "import Optimality"; echo "import Density"; cat "$here/DumpCore.lean"; echo "#dump_stmts $names"; } \
  > "$co/optimality/.DumpStmts.lean"
{ echo "import Solution"; echo "import Lean"; cat "$here/DumpCore.lean"; echo -n "#dump_stmts";
  for t in mordell ionascu_wilson_1320 ionascu_wilson_9240 mod_2762760 salez_120120 salez_2042040 \
           salez_38798760 salez_892371480; do echo -n " ErdosStraus.$t"; done; echo; } > "$co/.DumpStmts.lean"
(cd "$co/optimality" && lake env lean .DumpStmts.lean) > "$out-opt.txt"
(cd "$co" && lake env lean .DumpStmts.lean) > "$out-root.txt"
rm -f "$co/optimality/.DumpStmts.lean" "$co/.DumpStmts.lean"
