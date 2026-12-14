#!/bin/bash
# gen.sh D|E n "3^4 5^2 ..." -> certs/{D,E}_n.txt , then check with dchk
kind=$1; n=$2; shift 2; f="$*"
args=""; k=0
for t in $f; do p=${t%^*}; e=${t#*^}; args="$args $p $e"; k=$((k+1)); done
ulimit -s unlimited
if [ $kind = D ]; then ./bb2 $k $args -emit certs/D_$n.txt > certs/D_$n.log 2>&1; else ./bb3 $k $args -emit certs/E_$n.txt > certs/E_$n.log 2>&1; fi
r=$(grep result certs/${kind}_$n.log)
c=$(./chk/target/release/dchk certs/${kind}_$n.txt)
echo "$kind $n | $r | $c"
