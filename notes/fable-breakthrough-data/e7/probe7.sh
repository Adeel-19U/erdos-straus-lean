#!/bin/sh
# for q in 19 23: descend through Q, stop at the first timeout
for q in 23 19; do
  for Q in 1009 211 101 53 37 29; do
    [ "$Q" -le "$q" ] && continue
    OUT=$(./runlim.sh 100 L_${q}_${Q} 5 4 7 3 11 2 13 2 $q 2 $Q 1)
    echo "$OUT"
    case "$OUT" in *TIMEOUT*) break;; esac
  done
done
