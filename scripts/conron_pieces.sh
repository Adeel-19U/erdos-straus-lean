#!/usr/bin/env bash
# Replay a generated proof in the independent con-ron kernel one module at a time, for proofs
# too large to replay in one export on a small machine. Each module's theorems are exported
# with their dependencies and checked; every declaration of the final theorem's closure is in
# some module, so together the runs cover all of it.
#   usage: scripts/conron_pieces.sh ErdosStraus/Salez6 ErdosStraus/Salez6.lean ...
set -euo pipefail
cd "$(dirname "$0")/.."
TMP=$(mktemp -d); trap 'rm -rf "$TMP"' EXIT
files=()
for a in "$@"; do if [ -d "$a" ]; then files+=("$a"/*.lean); else files+=("$a"); fi; done
fail=0
for f in "${files[@]}"; do
  mod=$(echo "${f%.lean}" | tr / .)
  names=$(grep -oP '^theorem \K[^ ]+' "$f" || true)
  [ -z "$names" ] && continue
  lake env leanexport "$mod" -- $names > "$TMP/x.export"
  if out=$(con-ron --jobs=1 "$TMP/x.export" 2>&1 | tail -1) && echo "$out" | grep -q accepted; then
    echo "ok   $mod: $out"
  else
    echo "FAIL $mod: $out"; fail=1
  fi
done
exit $fail
