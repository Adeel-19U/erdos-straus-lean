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
if ! DATA="$WORK/data" NOBUILD=1 bash scripts/regenerate.sh > "$WORK/regenerate.log" 2>&1; then
  cat "$WORK/regenerate.log"; echo "FAILED: regeneration did not complete"; exit 1
fi
grep -E "exceptions|listed|classes|wrote|built|candidates" "$WORK/regenerate.log" || true
changes=$(git status --porcelain --untracked-files=all)
if [ -z "$changes" ]; then
  echo "REPRODUCIBLE: regenerated files are identical to the committed ones, and nothing new appeared"
else
  echo "$changes"; git diff --stat
  echo "DIFFERENT: see the changes above"; exit 1
fi
