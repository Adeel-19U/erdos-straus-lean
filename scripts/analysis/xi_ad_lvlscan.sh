#!/bin/bash
# usage: xi_ad_lvlscan.sh j pmin pmax  (needs /tmp/fastad from xi_fastad.c): notes/xi5-ad.md §3.3
# all primes p in [a,b), all tau with 2 <= tau <= (p-8)/8, level j, via xi_fastad
j=$1; a=$2; b=$3
for p in $(python3 -c "
from sympy import primerange; print(' '.join(map(str,primerange($a,$b))))"); do
  tm=$(( (p-8)/8 )); [ $tm -lt 2 ] && continue
  ts=$(seq 2 $tm | tr '\n' ' ')
  echo $ts | xargs -n 60 | while read t; do /tmp/fastad $j $p $((p+1)) 1 0 $t 2>/dev/null; done
done
