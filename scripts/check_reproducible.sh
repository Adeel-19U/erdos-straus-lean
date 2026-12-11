#!/usr/bin/env bash
# Reproducibility check: regenerate every generated file from the committed scripts, starting
# from an empty data directory in a clean checkout of HEAD, and compare with the committed files.
# Prints the counts the generators report; exits non-zero if any committed file differs.
#   usage: scripts/check_reproducible.sh [workdir]
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
WORK="${1:-$(mktemp -d)}"
git -C "$ROOT" worktree add --detach "$WORK/tree" HEAD >/dev/null
trap 'git -C "$ROOT" worktree remove --force "$WORK/tree"' EXIT
cd "$WORK/tree"
DATA="$WORK/data" NOBUILD=1 bash scripts/regenerate.sh 2>&1 | tee "$WORK/regenerate.log" | grep -E "exceptions|listed|classes|wrote|built" || true
if git diff --quiet -- ErdosStraus Challenge.lean Solution.lean ErdosStraus.lean; then
  echo "REPRODUCIBLE: regenerated files are identical to the committed ones"
else
  git diff --stat -- ErdosStraus Challenge.lean Solution.lean ErdosStraus.lean
  echo "DIFFERENT: see the diff above"; exit 1
fi
