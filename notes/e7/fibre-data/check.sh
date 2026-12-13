#!/bin/bash
# Brief 97 (E7): reproduce every number in notes/e7/fibre.md (about 10 s; the optional 4725 run takes ~100 s).
set -e; cd "$(dirname "$0")"
gcc -O3 -march=native -o fibre fibre.c; gcc -O3 -march=native -o brute brute.c
echo "== small cases: fibre (each p || N) vs plain exhaustive search (brute, no pruning) =="
for n in 105 135 165 189; do ./brute $n | cut -d';' -f1; done
for a in "105 3" "105 5" "105 7" "135 5" "165 3" "165 5" "165 11" "189 7"; do ./fibre $a 2>/dev/null | grep -o "minU([0-9]*) = [0-9]*"; done
echo "== medium cases: fibre vs brute with pruning =="
for n in 315 375 495 525 585 693 735; do ./brute $n prune | cut -d';' -f1; done
for a in "315 5" "315 7" "375 3" "495 5" "495 11" "525 3" "525 7" "585 13" "693 7" "693 11" "735 3" "735 5"; do ./fibre $a 2>/dev/null | grep -o "minU([0-9]*) = [0-9]*"; done
echo "== exact minima for 945 and 1575, three ways where possible =="
./fibre 945 7 2>/dev/null | grep minU; ./fibre 945 5 2>/dev/null | grep minU; ./brute 945 prune
./fibre 1575 7 2>/dev/null | grep minU; ./brute 1575 prune
echo "== thresholds with certificate traces (certs/) =="
mkdir -p certs
./fibre 945 7 174 certs/minU945_ge175_p7.txt | tail -1
./fibre 945 5 174 certs/minU945_ge175_p5.txt | tail -1
./fibre 1575 7 293 certs/minU1575_ge294_p7.txt | tail -1
./brute 945 prune 174; ./brute 1575 prune 293
echo "== sweep over capacity-test survivors <= 10^5 =="
python3 sweep.py 100000 20
if [ "$1" = full ]; then echo "== minU(4725) (about 100 s) =="; ./brute 4725 prune; fi
