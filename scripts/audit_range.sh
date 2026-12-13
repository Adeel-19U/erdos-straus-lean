#!/usr/bin/env bash
# Axiom audit of the range library (ErdosStrausRange, Brief 128): every theorem in RangeAudit.lean must use only the standard axioms (a subset of
# propext, Classical.choice, Quot.sound), and none may use sorryAx.
#   usage (after `lake build ErdosStrausRange` (about 25 min, plus about 30 min for E11)): scripts/audit_range.sh
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(lake env lean RangeAudit.lean)
echo "$out"
want=$(grep -c '^#print axioms' RangeAudit.lean)
got=$(echo "$out" | grep -c 'depends on axioms\|does not depend on any axioms' || true)
bad=$(echo "$out" | grep 'depends on axioms' | sed 's/.*depends on axioms: \[//; s/\]$//' | tr ',' '\n' \
      | sed 's/^ *//' | grep -vxE 'propext|Classical.choice|Quot.sound' || true)
if [ "$got" != "$want" ] || [ -n "$bad" ]; then
  echo "AUDIT FAILED: $got of $want theorems reported; non-standard axioms: ${bad:-none}"; exit 1
fi
echo "AUDIT OK: $want theorems, standard axioms only"
