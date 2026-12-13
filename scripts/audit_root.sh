#!/usr/bin/env bash
# Axiom audit of the root package: every theorem in RootAudit.lean must use only the standard axioms (a subset of
# propext, Classical.choice, Quot.sound), and none may use sorryAx.
#   usage (after `lake build` at the repo root): scripts/audit_root.sh
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(lake env lean RootAudit.lean)
echo "$out"
want=$(grep -c '^#print axioms' RootAudit.lean)
got=$(echo "$out" | grep -c 'depends on axioms\|does not depend on any axioms' || true)
bad=$(echo "$out" | grep 'depends on axioms' | sed 's/.*depends on axioms: \[//; s/\]$//' | tr ',' '\n' \
      | sed 's/^ *//' | grep -vxE 'propext|Classical.choice|Quot.sound' || true)
if [ "$got" != "$want" ] || [ -n "$bad" ]; then
  echo "AUDIT FAILED: $got of $want theorems reported; non-standard axioms: ${bad:-none}"; exit 1
fi
echo "AUDIT OK: $want theorems, standard axioms only"
