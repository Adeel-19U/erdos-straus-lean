#!/bin/sh
# usage: runlim.sh timeout tag p6 p7 [p5]   -- limit system (3; 5,7,11,13|p5.., p6, p7) with caps 7;4,3,2,2,2,2
T=$1; TAG=$2; shift 2
ulimit -s unlimited
S=$(date +%s)
R=$(timeout $T ./bbL 7 3 7 "$@" -maxnodes 60000000 -quiet -emit certL/$TAG.txt 2>&1)
echo "$TAG | $* | ${R:-TIMEOUT} | $(( $(date +%s) - S ))s"
