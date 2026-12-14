#!/bin/sh
for Q in 47 43 41; do
  OUT=$(./runlim.sh 240 L_23_${Q} 5 4 7 3 11 2 13 2 23 2 $Q 1); echo "$OUT"
  case "$OUT" in *TIMEOUT*) rm -f certL/L_23_${Q}.txt; break;; esac
done
for Q in 151 127 113; do
  OUT=$(./runlim.sh 240 L_19_${Q} 5 4 7 3 11 2 13 2 19 2 $Q 1); echo "$OUT"
  case "$OUT" in *TIMEOUT*) rm -f certL/L_19_${Q}.txt; break;; esac
done
