#!/usr/bin/env bash
# Print the elaborated type of every theorem audited in optimality/Audit.lean, one per line:
#   <name> <structural hash of the type> <type, pretty-printed with explicit arguments>
# Used to check that a performance change leaves every statement identical: run it before and
# after (each after `lake build` in optimality/) and diff the two outputs.
#   usage: scripts/statement_types.sh > types.txt
set -euo pipefail
cd "$(dirname "$0")/../optimality"
mkdir -p .stmt
{
  cat <<'EOF'
import Optimality
import Density
open Lean Meta Elab Command in
elab "#stmt " n:ident : command => liftTermElabM do
  let c ← getConstInfo n.getId
  let t ← instantiateMVars c.type
  let mut o : Options := {}
  for k in [`pp.explicit, `pp.fullNames, `pp.universes, `pp.proofs] do o := o.setBool k true
  o := (o.insert `pp.deepTerms.threshold (.ofNat 1000000)).insert `format.width (.ofNat 1000000)
  let s ← withOptions (fun _ => o) (ppExpr t)
  IO.println s!"{n.getId} {t.hash} {(toString s).replace "\n" " "}"
EOF
  grep '^#print axioms' Audit.lean | sed 's/^#print axioms /#stmt /'
} > .stmt/Stmt.lean
lake env lean .stmt/Stmt.lean
